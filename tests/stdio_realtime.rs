//! Focused stdio streaming and buffered I/O integration tests.
//!
//! Library cases exercise buffered stdout/stderr on both the VM and reference
//! evaluator. Process cases exercise realtime stdout/stderr streaming and
//! stdin handling through the CLI with bounded waits so a regression cannot
//! hang the suite.
use std::{
    io::{Read, Write},
    path::{Path, PathBuf},
    process::{Child, Command, ExitStatus, Output, Stdio},
    sync::{
        atomic::{AtomicUsize, Ordering},
        mpsc::{self, RecvTimeoutError},
    },
    thread,
    time::{Duration, Instant},
};

use yuz::{
    hir::CheckedProgram,
    runtime,
    vm::{
        self,
        execute::{self, MemoryStats, Options},
    },
};

const ENGINES: [&str; 2] = ["vm", "reference"];
const PROCESS_TIMEOUT: Duration = Duration::from_secs(20);
const STREAM_TIMEOUT: Duration = Duration::from_secs(10);

fn checked(source: &str) -> CheckedProgram {
    yuz::compile_checked(source).unwrap_or_else(|e| panic!("compile failed: {e}\n{source}"))
}

fn compiles(source: &str) {
    yuz::compile_checked(source)
        .unwrap_or_else(|e| panic!("expected source to compile: {e}\n{source}"));
}

/// Execute one buffered program through the VM and reference evaluator.
/// Returns `((vm_stdout, vm_stderr), (ref_stdout, ref_stderr))`.
fn buffered_outputs(source: &str) -> ((String, String), (String, String)) {
    let checked_program = checked(source);
    let module = vm::lower::lower_checked(&checked_program, "main")
        .unwrap_or_else(|e| panic!("lower failed: {e}\n{source}"));
    vm::verify::verify(&module).unwrap();
    let stats = MemoryStats::default();
    let actual = execute::execute_with_memory_stats(&module, &Options::default(), &stats)
        .unwrap_or_else(|e| panic!("VM failed: {e}\n{source}"));
    let vm_out = (actual.stdout.clone(), actual.stderr.clone());
    drop(actual);
    assert_eq!(
        (stats.live_bytes(), stats.live_allocations()),
        (0, 0),
        "VM did not release heap values after execution"
    );
    let reference = runtime::execute(checked_program.program())
        .unwrap_or_else(|e| panic!("reference failed: {e}\n{source}"));
    ((vm_out.0, vm_out.1), (reference.stdout, reference.stderr))
}

#[test]
fn buffered_vm_and_reference_capture_stdout_and_stderr_separately() {
    // Checker shape/throws rules for existing and new std.io entry points.
    compiles("func main(){std.io.flush();}");
    compiles(
        "use std.io;func main() throws {const line=try io.readLine();const text=try io.readText();io.flush();}",
    );
    compiles(
        "use std.io;func main(){try{const line=try io.readLine();}catch e{}try{const text=try io.readText();}catch e{}}",
    );
    for invalid in [
        "func main(){std.io.flush(1);}",
        "func main(){std.io.flush[int]();}",
        "func main(){std.io.readLine();}",
        "func main(){std.io.readText();}",
        "func main() throws {const line=std.io.readLine();}",
        "func main() throws {const line=try std.io.readLine[int]();}",
        "func main() throws {const line=try std.io.readLine(1);}",
        "func main() throws {const text=try std.io.readText(1);}",
    ] {
        assert!(
            yuz::compile_checked(invalid).is_err(),
            "checker accepted invalid call: {invalid}"
        );
    }

    let source = r#"
        use std.io;
        func main() {
            io.print("a");
            io.flush();
            io.println(1);
            io.eprint("e");
            io.flush();
            io.eprintln("猫");
            io.print("b");
        }
    "#;
    let (vm, reference) = buffered_outputs(source);
    assert_eq!(vm.0, "a1\nb");
    assert_eq!(vm.1, "e猫\n");
    assert_eq!(reference.0, "a1\nb");
    assert_eq!(reference.1, "e猫\n");
    assert_eq!(vm, reference);
}

#[test]
fn buffered_output_preserves_formatting_without_newline_and_empty_stderr() {
    let source = r#"
        use std.io;
        struct P {a int;b bool;}
        func main() {
            io.print("猫");
            io.print(42);
            io.print(true);
            io.print('A');
            io.print(1.5);
            io.print([1, 2, 3]);
            io.print(P{a:7,b:true});
            io.println("!");
        }
    "#;
    let (vm, reference) = buffered_outputs(source);
    let expected = "猫42trueA1.5[1, 2, 3]P { a: 7, b: true }!\n";
    assert_eq!(vm.0, expected);
    assert_eq!(vm.1, "");
    assert_eq!(reference.0, expected);
    assert_eq!(reference.1, "");
}

static NEXT: AtomicUsize = AtomicUsize::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("target/stdio-realtime")
            .join(format!(
                "{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }

    fn write(&self, name: &str, source: &str) {
        std::fs::write(self.0.join(name), source).unwrap();
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn wait_with_timeout(child: &mut Child, timeout: Duration, label: &str) -> ExitStatus {
    let deadline = Instant::now() + timeout;
    loop {
        match child
            .try_wait()
            .unwrap_or_else(|e| panic!("wait for {label}: {e}"))
        {
            Some(status) => return status,
            None if Instant::now() >= deadline => {
                let _ = child.kill();
                let _ = child.wait();
                panic!("timed out after {timeout:?} waiting for {label}");
            }
            None => thread::sleep(Duration::from_millis(5)),
        }
    }
}

/// Run a one-shot CLI process with piped stdin/stdout/stderr, draining both
/// output streams on reader threads so the child cannot block on a full pipe.
fn run_cli(dir: &Path, args: &[&str], stdin_bytes: &[u8]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_yuz"))
        .current_dir(dir)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("spawn yuz {args:?}: {e}"));
    let mut stdin_pipe = child.stdin.take().unwrap();
    let input = stdin_bytes.to_vec();
    let input_writer = thread::spawn(move || {
        let _ = stdin_pipe.write_all(&input);
    });
    let stdout_pipe = child.stdout.take().unwrap();
    let stdout_reader = thread::spawn(move || {
        let mut stdout = stdout_pipe;
        let mut bytes = Vec::new();
        let _ = stdout.read_to_end(&mut bytes);
        bytes
    });
    let stderr_pipe = child.stderr.take().unwrap();
    let stderr_reader = thread::spawn(move || {
        let mut stderr = stderr_pipe;
        let mut bytes = Vec::new();
        let _ = stderr.read_to_end(&mut bytes);
        bytes
    });
    let status = wait_with_timeout(&mut child, PROCESS_TIMEOUT, &format!("yuz {args:?}"));
    input_writer.join().ok();
    let stdout = stdout_reader.join().unwrap_or_default();
    let stderr = stderr_reader.join().unwrap_or_default();
    Output {
        status,
        stdout,
        stderr,
    }
}

fn assert_streams_before_blocking_stdin(engine: &str) {
    let dir = TempDir::new();
    dir.write(
        "main.yuz",
        r#"use std.io;
func main() throws {
    io.println("ready");
    io.flush();
    const line = try io.readLine();
    io.println(line ?? "<eof>");
}
"#,
    );
    let mut child = Command::new(env!("CARGO_BIN_EXE_yuz"))
        .current_dir(dir.path())
        .args(["run", "main.yuz", "--engine", engine])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("spawn yuz: {e}"));
    let mut child_stdin = child.stdin.take().unwrap();
    let child_stdout = child.stdout.take().unwrap();
    let child_stderr = child.stderr.take().unwrap();

    let (chunks, received) = mpsc::channel::<Vec<u8>>();
    let stdout_reader = thread::spawn(move || {
        let mut stdout = child_stdout;
        let mut buf = [0u8; 64];
        loop {
            match stdout.read(&mut buf) {
                Ok(0) | Err(_) => break,
                Ok(n) => {
                    if chunks.send(buf[..n].to_vec()).is_err() {
                        break;
                    }
                }
            }
        }
    });
    let stderr_reader = thread::spawn(move || {
        let mut stderr = child_stderr;
        let mut bytes = Vec::new();
        let _ = stderr.read_to_end(&mut bytes);
        bytes
    });

    // The child is blocked in readLine here: no stdin has been written and the
    // pipe is still open. Old buffer-until-exit behavior would never send the
    // first line while the process is still alive.
    let deadline = Instant::now() + STREAM_TIMEOUT;
    let mut early = Vec::new();
    loop {
        if early.contains(&b'\n') {
            break;
        }
        let remaining = deadline
            .checked_duration_since(Instant::now())
            .unwrap_or(Duration::ZERO);
        if remaining.is_zero() {
            let _ = child.kill();
            let _ = child.wait();
            panic!(
                "engine {engine}: no stdout line arrived while blocked on stdin; observed {:?}",
                String::from_utf8_lossy(&early)
            );
        }
        match received.recv_timeout(remaining) {
            Ok(chunk) => early.extend_from_slice(&chunk),
            Err(RecvTimeoutError::Timeout) => {
                let _ = child.kill();
                let _ = child.wait();
                panic!(
                    "engine {engine}: output was buffered instead of streamed before stdin; observed {:?}",
                    String::from_utf8_lossy(&early)
                );
            }
            Err(RecvTimeoutError::Disconnected) => {
                let status = child.wait().unwrap();
                let stderr = stderr_reader.join().unwrap_or_default();
                panic!(
                    "engine {engine}: process exited before its first stdout line (status={status}, stdout={:?}, stderr={:?})",
                    String::from_utf8_lossy(&early),
                    String::from_utf8_lossy(&stderr)
                );
            }
        }
    }
    assert_eq!(early, b"ready\n", "engine {engine}: first streamed line");

    child_stdin.write_all(b"hello\n").unwrap();
    drop(child_stdin);
    let status = wait_with_timeout(
        &mut child,
        PROCESS_TIMEOUT,
        &format!("engine {engine} realtime run"),
    );
    stdout_reader.join().expect("stdout reader thread");
    let stderr = stderr_reader.join().expect("stderr reader thread");
    let mut rest = Vec::new();
    while let Ok(chunk) = received.try_recv() {
        rest.extend_from_slice(&chunk);
    }
    assert!(
        status.success(),
        "engine {engine}: status={status} stderr={:?}",
        String::from_utf8_lossy(&stderr)
    );
    assert_eq!(
        rest, b"hello\n",
        "engine {engine}: remaining stdout after stdin closed"
    );
    assert!(
        stderr.is_empty(),
        "engine {engine}: unexpected stderr {:?}",
        String::from_utf8_lossy(&stderr)
    );
}

#[test]
fn realtime_print_is_visible_before_blocking_stdin_on_vm_and_reference() {
    for engine in ENGINES {
        assert_streams_before_blocking_stdin(engine);
    }
}

#[test]
fn readline_handles_multiple_lines_empty_line_crlf_and_eof() {
    let source = r#"use std.io;
func line_or_eof() string throws {
    const line = try io.readLine();
    return line ?? "<eof>";
}
func main() throws {
    io.println(try line_or_eof());
    io.println(try line_or_eof());
    io.println(try line_or_eof());
    io.println(try line_or_eof());
}
"#;
    let dir = TempDir::new();
    dir.write("main.yuz", source);
    for engine in ENGINES {
        let output = run_cli(
            dir.path(),
            &["run", "main.yuz", "--engine", engine],
            b"one\n\nthree\r\n",
        );
        assert!(
            output.status.success(),
            "engine {engine}: stdout={:?} stderr={:?}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, b"one\n\nthree\n<eof>\n", "engine {engine}");
        assert!(
            output.stderr.is_empty(),
            "engine {engine}: stderr={:?}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn readtext_preserves_all_remaining_stdin_bytes() {
    let source = r#"use std.io;
func main() throws {
    const text = try io.readText();
    io.print(text);
    io.print("|done");
    io.flush();
}
"#;
    let dir = TempDir::new();
    dir.write("main.yuz", source);
    let cases: [(&[u8], &[u8]); 2] = [
        (
            "line1\nline2 猫😀\n".as_bytes(),
            "line1\nline2 猫😀\n|done".as_bytes(),
        ),
        (b"", b"|done"),
    ];
    for engine in ENGINES {
        for (input, expected) in cases {
            let output = run_cli(dir.path(), &["run", "main.yuz", "--engine", engine], input);
            assert!(
                output.status.success(),
                "engine {engine}: stdin={input:?} stderr={:?}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert_eq!(output.stdout, expected, "engine {engine}: stdin={input:?}");
            assert!(
                output.stderr.is_empty(),
                "engine {engine}: stderr={:?}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }
}

#[test]
fn invalid_utf8_stdin_is_catchable_business_error_not_diagnostic() {
    let cases = [
        (
            "readline",
            r#"use std.io;
func main() {
    try {
        const line = try io.readLine();
        panic("unexpected");
    } catch e {
        assert(e.message() != "");
        io.println("caught");
    }
}
"#,
        ),
        (
            "readtext",
            r#"use std.io;
func main() {
    try {
        const text = try io.readText();
        panic("unexpected");
    } catch e {
        assert(e.message() != "");
        io.println("caught");
    }
}
"#,
        ),
    ];
    let invalid = [0xffu8, 0xfe, b'\n'];
    for (label, source) in cases {
        let dir = TempDir::new();
        dir.write("main.yuz", source);
        for engine in ENGINES {
            let output = run_cli(
                dir.path(),
                &["run", "main.yuz", "--engine", engine],
                &invalid,
            );
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(
                output.status.success(),
                "{label}/{engine}: status={} stdout={:?} stderr={stderr}",
                output.status,
                String::from_utf8_lossy(&output.stdout)
            );
            assert_eq!(output.stdout, b"caught\n", "{label}/{engine}");
            assert!(
                output.stderr.is_empty(),
                "{label}/{engine}: expected no uncaught diagnostic, got {stderr:?}"
            );
        }
    }
}

fn assert_failure_streams(
    engine: &str,
    source: &str,
    expected_stdout: &[u8],
    stderr_prefix: &[u8],
    diagnostic: &str,
) {
    let dir = TempDir::new();
    dir.write("main.yuz", source);
    let output = run_cli(dir.path(), &["run", "main.yuz", "--engine", engine], b"");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success(),
        "engine {engine}: expected failure; stdout={:?} stderr={stderr}",
        String::from_utf8_lossy(&output.stdout)
    );
    assert_eq!(
        output.stdout, expected_stdout,
        "engine {engine}: pre-failure stdout must not be lost or duplicated"
    );
    assert!(
        output.stderr.starts_with(stderr_prefix),
        "engine {engine}: expected stderr to start with {:?}, got {stderr:?}",
        String::from_utf8_lossy(stderr_prefix)
    );
    assert!(
        stderr.contains(diagnostic),
        "engine {engine}: expected diagnostic {diagnostic:?} on stderr, got {stderr:?}"
    );
}

#[test]
fn realtime_output_survives_panic_assert_and_uncaught_error() {
    let panic_source = r#"use std.io;
func main() {
    io.println("before-panic");
    io.eprintln("err-panic");
    panic("boom");
}
"#;
    let assert_source = r#"use std.io;
func main() {
    io.println("before-assert");
    io.eprintln("err-assert");
    assert(false);
}
"#;
    let error_source = r#"use std.io;
func main() throws {
    io.println("before-error");
    io.eprintln("err-error");
    throw Error("escaped-boom");
}
"#;
    for engine in ENGINES {
        assert_failure_streams(
            engine,
            panic_source,
            b"before-panic\n",
            b"err-panic\n",
            "panic: boom",
        );
        assert_failure_streams(
            engine,
            assert_source,
            b"before-assert\n",
            b"err-assert\n",
            "assertion failed",
        );
        assert_failure_streams(
            engine,
            error_source,
            b"before-error\n",
            b"err-error\n",
            "uncaught Error: escaped-boom",
        );
    }
}

#[test]
fn cli_does_not_duplicate_realtime_output() {
    let dir = TempDir::new();
    dir.write(
        "main.yuz",
        "use std.io;\nfunc main() {\n    io.println(\"once\");\n}\n",
    );
    for engine in ENGINES {
        let output = run_cli(dir.path(), &["run", "main.yuz", "--engine", engine], b"");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "engine {engine}: stderr={stderr}");
        assert_eq!(output.stdout, b"once\n", "engine {engine}");
        assert!(output.stderr.is_empty(), "engine {engine}: stderr={stderr}");
    }
}

#[test]
fn debug_test_command_orders_program_output_before_pass_summary() {
    let dir = TempDir::new();
    dir.write(
        "tests.yuz",
        "use std.io;\nfunc test_log() {\n    io.println(\"inside\");\n}\n",
    );
    for engine in ENGINES {
        let output = run_cli(dir.path(), &["test", "tests.yuz", "--engine", engine], b"");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            output.status.success(),
            "engine {engine}: stdout={:?} stderr={stderr}",
            String::from_utf8_lossy(&output.stdout)
        );
        assert_eq!(
            output.stdout, b"inside\nPASS test_log\n1 passed; 0 failed\n",
            "engine {engine}: program output must precede PASS and summary"
        );
        assert!(output.stderr.is_empty(), "engine {engine}: stderr={stderr}");
    }
}

#[test]
fn realtime_vm_and_reference_process_streams_stderr() {
    let dir = TempDir::new();
    dir.write(
        "main.yuz",
        r#"use std.io;
func main() {
    io.eprintln("err");
    io.println("out");
    io.flush();
}
"#,
    );
    for engine in ENGINES {
        let output = run_cli(dir.path(), &["run", "main.yuz", "--engine", engine], b"");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "engine {engine}: stderr={stderr}");
        assert_eq!(output.stdout, b"out\n", "engine {engine}");
        assert_eq!(output.stderr, b"err\n", "engine {engine}");
    }
}
