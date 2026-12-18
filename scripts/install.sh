#!/bin/sh
# Linux x86_64 source installer. No LLVM features are enabled.
set -eu
umask 077

REPOSITORY=https://github.com/FallingSkyQwQ/yuz.git
RUST_VERSION=1.99.1
RUSTUP_URL=https://static.rust-lang.org/rustup/dist/x86_64-unknown-linux-gnu/rustup-init
check_only=0
skip_tools=0
update_path=1
prefix=
ref=main
workdir=
tmp_base=

fail() {
    printf 'yuz installer: %s\n' "$*" >&2
    exit 1
}

usage() {
    cat <<'HELP'
Usage: sh install.sh [options]

Build and install Yuz from https://github.com/FallingSkyQwQ/yuz.git.
Linux x86_64 only; Rust 1.99.1; default Cargo features (no LLVM).

  --check                   Read-only checks; no downloads or installations
  --skip-toolchain-install  Fail if native tools, Rustup, or pinned Rust are missing
  --no-path-update          Do not append to ~/.profile
  --prefix PATH             Absolute, user-writable prefix (default: $HOME/.yuz)
  --ref REF                 Git branch, tag, or full 40-hex commit (default: main)
  --help                    Show this help

Missing native tools are installed using apt-get, dnf, pacman, or zypper.
Only native package installation may use sudo and prompt for authentication.
Rustup and Cargo always run as the invoking user. Existing unmanaged Cargo
files in CARGO_HOME/bin are never overwritten. Use a separate CARGO_HOME
(and, if desired, RUSTUP_HOME) or provision Rustup yourself in that case.
HELP
}

while [ "$#" -gt 0 ]; do
    case $1 in
        --check) check_only=1; shift ;;
        --skip-toolchain-install) skip_tools=1; shift ;;
        --no-path-update) update_path=0; shift ;;
        --prefix|--ref)
            option=$1
            [ "$#" -ge 2 ] || fail "$option requires a value"
            [ -n "$2" ] || fail "$option requires a nonempty value"
            case $option in
                --prefix) prefix=$2 ;;
                --ref) ref=$2 ;;
            esac
            shift 2
            ;;
        --help) usage; exit 0 ;;
        *) fail "unknown option: $1 (use --help)" ;;
    esac
done

os=$(uname -s) || fail 'cannot determine operating system'
[ "$os" = Linux ] || fail "unsupported platform: $os; Linux x86_64 only; use the separate Windows installer"
arch=$(uname -m) || fail 'cannot determine architecture'
[ "$arch" = x86_64 ] || fail "Linux x86_64 only (detected $arch)"
[ -n "${HOME:-}" ] || fail 'HOME must be set to an absolute user directory'

# These paths enter PATH or diagnostics. Newlines and PATH separators are not safe.
newline='
'
carriage_return=$(printf '\r')
validate_path_text() {
    case $1 in
        /*) ;;
        *) fail "$2 must be an absolute path" ;;
    esac
    case $1 in
        *"$newline"*|*"$carriage_return"*|*:*) fail "$2 must not contain newlines, carriage returns, or ':'" ;;
    esac
    case "$1/" in
        */./*|*/../*|*//*) fail "$2 must not contain '.', '..', or empty path components" ;;
    esac
}

# Resolve the existing ancestor without creating anything. Reject system locations,
# including symlink aliases, before any install. The returned path is absolute.
writable_user_path() {
    path=$1
    label=$2
    while [ "$path" != / ] && [ "${path%/}" != "$path" ]; do path=${path%/}; done
    validate_path_text "$path" "$label"
    probe=$path
    suffix=
    while [ ! -e "$probe" ] && [ ! -L "$probe" ]; do
        suffix=/${probe##*/}$suffix
        probe=${probe%/*}
        [ -n "$probe" ] || probe=/
    done
    [ -d "$probe" ] || fail "$label has a non-directory or dangling symlink ancestor: $probe"
    [ -w "$probe" ] && [ -x "$probe" ] || fail "$label is not user-writable: $probe (choose a user prefix; do not run Cargo with sudo)"
    physical=$(CDPATH= cd -P "$probe" && pwd -P) || fail "cannot resolve $label"
    if [ "$physical" = / ]; then physical=; fi
    resolved=$physical$suffix
    [ -n "$resolved" ] || resolved=/
    validate_path_text "$resolved" "$label"
    case $resolved in
        /|/bin|/bin/*|/sbin|/sbin/*|/usr|/usr/*|/etc|/etc/*|/lib|/lib/*|/lib64|/lib64/*|/boot|/boot/*|/dev|/dev/*|/proc|/proc/*|/sys|/sys/*|/run|/run/*|/var|/var/*|/opt|/opt/*|/home|/root)
            fail "$label must be a user directory, not a system directory: $resolved"
            ;;
    esac
    printf '%s\n' "$resolved"
}

[ -n "$prefix" ] || prefix=$HOME/.yuz
prefix=$(writable_user_path "$prefix" 'installation prefix')
cargo_home=$(writable_user_path "${CARGO_HOME:-$HOME/.cargo}" CARGO_HOME)
rustup_home=$(writable_user_path "${RUSTUP_HOME:-$HOME/.rustup}" RUSTUP_HOME)
export CARGO_HOME=$cargo_home RUSTUP_HOME=$rustup_home
# Never let a proxy invocation auto-install a different toolchain.
export RUSTUP_AUTO_INSTALL=0 RUSTUP_NO_UPDATE_CHECK=1

# A conservative character set forbids option/refspec/shell injection even before
# Git is available. Git provides the authoritative branch/ref validation below.
case $ref in
    ''|-*|*[!A-Za-z0-9_./-]*) fail '--ref must be a safe branch/tag name or a full 40-hex commit' ;;
esac
is_commit=0
if [ "${#ref}" -eq 40 ]; then
    case $ref in *[!0-9a-fA-F]*) ;; *) is_commit=1 ;; esac
fi
validate_ref() {
    if [ "$is_commit" -eq 0 ]; then
        git check-ref-format --branch "$ref" >/dev/null 2>&1 || fail "invalid Git ref: $ref"
    fi
}
if command -v git >/dev/null 2>&1; then validate_ref; fi

profile=$HOME/.profile
if [ "$update_path" -eq 1 ]; then
    validate_path_text "$HOME" HOME
    [ -d "$HOME" ] || fail 'HOME is not a directory'
    if [ -e "$profile" ] || [ -L "$profile" ]; then
        [ ! -L "$profile" ] && [ -f "$profile" ] && [ -r "$profile" ] && [ -w "$profile" ] ||
            fail '~/.profile must be a readable, writable regular file, not a symlink (or use --no-path-update)'
    else
        [ -w "$HOME" ] && [ -x "$HOME" ] || fail 'cannot create ~/.profile (or use --no-path-update)'
    fi
fi

native_missing=
for tool in curl git cc make pkg-config; do
    if ! command -v "$tool" >/dev/null 2>&1; then native_missing="$native_missing $tool"; fi
done
package_manager=
if [ -n "$native_missing" ]; then
    for candidate in apt-get dnf pacman zypper; do
        if command -v "$candidate" >/dev/null 2>&1; then package_manager=$candidate; break; fi
    done
fi
rustup_cmd=$cargo_home/bin/rustup
cargo_cmd=$cargo_home/bin/cargo
rustup_missing=0
cargo_missing=0
pinned_missing=0
[ -x "$rustup_cmd" ] || rustup_missing=1
[ -x "$cargo_cmd" ] || cargo_missing=1
pinned_dir=$rustup_home/toolchains/$RUST_VERSION-x86_64-unknown-linux-gnu
if [ ! -x "$pinned_dir/bin/rustc" ] || [ ! -x "$pinned_dir/bin/cargo" ]; then pinned_missing=1; fi

unmanaged=0
if [ "$rustup_missing" -eq 1 ]; then
    for tool in cargo rustc rustup rustdoc rustfmt cargo-fmt cargo-clippy clippy-driver rust-gdb rust-gdbgui rust-lldb rust-analyzer; do
        if [ -e "$cargo_home/bin/$tool" ] || [ -L "$cargo_home/bin/$tool" ]; then unmanaged=1; fi
    done
fi
checksum_tool=
if command -v sha256sum >/dev/null 2>&1; then
    checksum_tool=sha256sum
elif command -v shasum >/dev/null 2>&1; then
    checksum_tool=shasum
fi

if [ "$check_only" -eq 1 ]; then
    printf 'Platform: Linux x86_64\nPrefix: %s\nRef: %s\n' "$prefix" "$ref"
    for tool in curl git cc make pkg-config; do
        if command -v "$tool" >/dev/null 2>&1; then
            printf '%s: available\n' "$tool"
        else
            printf '%s: missing\n' "$tool"
        fi
    done
    printf 'Rustup (%s): ' "$rustup_cmd"
    if [ "$rustup_missing" -eq 0 ]; then printf 'available\n'; else printf 'missing\n'; fi
    printf 'Cargo (%s): ' "$cargo_cmd"
    if [ "$cargo_missing" -eq 0 ]; then printf 'available\n'; else printf 'missing\n'; fi
    printf 'Rust %s (%s): ' "$RUST_VERSION" "$pinned_dir"
    if [ "$pinned_missing" -eq 0 ]; then printf 'available\n'; else printf 'missing\n'; fi
    [ "$unmanaged" -eq 0 ] || fail 'unmanaged Rust files exist in CARGO_HOME/bin; choose a separate CARGO_HOME or provision Rustup manually'
    if [ -n "$native_missing" ] && [ -z "$package_manager" ]; then
        fail "missing native tools:$native_missing; no supported package manager (apt-get/dnf/pacman/zypper); install them manually"
    fi
    if [ "$rustup_missing" -eq 1 ] && [ -z "$checksum_tool" ]; then fail 'Rustup verification requires sha256sum (coreutils) or shasum'; fi
    if [ -n "$native_missing" ] || [ "$rustup_missing" -eq 1 ] || [ "$cargo_missing" -eq 1 ] || [ "$pinned_missing" -eq 1 ]; then
        fail 'prerequisites are missing; --check made no changes and used no network; run without --check to install, or provision them manually'
    fi
    printf 'Checks passed; no changes or network access.\n'
    exit 0
fi

[ "$unmanaged" -eq 0 ] || fail 'refusing to overwrite unmanaged Rust files in CARGO_HOME/bin; choose a separate CARGO_HOME or provision Rustup manually'
if [ "$rustup_missing" -eq 0 ] && [ "$cargo_missing" -eq 1 ]; then
    fail "Rustup exists but its Cargo proxy is missing at $cargo_cmd; repair Rustup manually"
fi
if [ "$skip_tools" -eq 1 ]; then
    if [ -n "$native_missing" ] || [ "$rustup_missing" -eq 1 ] || [ "$cargo_missing" -eq 1 ] || [ "$pinned_missing" -eq 1 ]; then
        fail "--skip-toolchain-install: prerequisites missing (native:$native_missing; Rustup missing=$rustup_missing; Cargo missing=$cargo_missing; Rust $RUST_VERSION missing=$pinned_missing); run --check for details"
    fi
fi
if [ "$rustup_missing" -eq 1 ]; then
    [ -n "$checksum_tool" ] || fail 'Rustup verification requires sha256sum (coreutils) or shasum; install it manually'
    if command -v cargo >/dev/null 2>&1; then
        printf 'Existing Cargo outside CARGO_HOME will be left unchanged; installing Rustup into %s.\n' "$cargo_home"
    fi
fi

as_package_root() {
    if [ "$(id -u)" -eq 0 ]; then
        "$@"
    else
        command -v sudo >/dev/null 2>&1 || fail "native packages require root; sudo is unavailable; ask an administrator to install the listed packages"
        sudo "$@"
    fi
}

if [ -n "$native_missing" ]; then
    [ -n "$package_manager" ] || fail "missing native tools:$native_missing; no supported package manager (apt-get/dnf/pacman/zypper); install them manually"
    printf 'Missing native tools:%s. Installing packages with %s; sudo may prompt if not root.\n' "$native_missing" "$package_manager"
    case $package_manager in
        apt-get)
            as_package_root apt-get update || fail 'apt-get update failed; no system upgrade was attempted'
            as_package_root apt-get install -y --no-upgrade build-essential git curl ca-certificates pkg-config || fail 'apt-get package installation failed'
            ;;
        dnf)
            as_package_root dnf install -y gcc gcc-c++ make git curl ca-certificates pkgconf-pkg-config || fail 'dnf package installation failed'
            ;;
        pacman)
            as_package_root pacman -S --needed --noconfirm base-devel git curl ca-certificates pkgconf || fail 'pacman package installation failed; check repository databases manually (no sync or system upgrade was attempted)'
            ;;
        zypper)
            as_package_root zypper --non-interactive install --no-recommends gcc gcc-c++ make git curl ca-certificates pkg-config || fail 'zypper package installation failed'
            ;;
    esac
    for tool in curl git cc make pkg-config; do
        command -v "$tool" >/dev/null 2>&1 || fail "package installation did not provide $tool; install it manually"
    done
fi
validate_ref
command -v mktemp >/dev/null 2>&1 || fail 'mktemp is required (install coreutils)'

# Only this private, verified temporary directory is ever removed.
cleanup() {
    status=$?
    trap - 0
    if [ -n "$workdir" ] && [ -n "$tmp_base" ]; then
        case $workdir in
            "$tmp_base"/yuz-install.*)
                leaf=${workdir#"$tmp_base"/}
                case $leaf in
                    */*|'') ;;
                    *)
                        if [ -d "$workdir" ] && [ ! -L "$workdir" ]; then
                            physical=$(CDPATH= cd -P "$workdir" 2>/dev/null && pwd -P) || physical=
                            if [ "$physical" = "$workdir" ]; then
                                rm -rf "$workdir" || printf 'Could not remove temporary directory: %s\n' "$workdir" >&2
                            fi
                        fi
                        ;;
                esac
                ;;
        esac
    fi
    exit "$status"
}

tmp_input=${TMPDIR:-/tmp}
while [ "$tmp_input" != / ] && [ "${tmp_input%/}" != "$tmp_input" ]; do tmp_input=${tmp_input%/}; done
validate_path_text "$tmp_input" TMPDIR
[ -d "$tmp_input" ] && [ -w "$tmp_input" ] && [ -x "$tmp_input" ] || fail 'TMPDIR must be an existing writable directory'
tmp_base=$(CDPATH= cd -P "$tmp_input" && pwd -P) || fail 'cannot resolve TMPDIR'
# Avoid a double slash at the filesystem root, while retaining an absolute path.
[ "$tmp_base" != / ] || fail 'TMPDIR must not be the filesystem root'
workdir=$(mktemp -d "$tmp_base/yuz-install.XXXXXXXXXX") || fail 'cannot create temporary directory'
trap cleanup 0
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
case $workdir in "$tmp_base"/yuz-install.*) ;; *) fail 'mktemp returned an unexpected path; not removing it' ;; esac
[ -d "$workdir" ] && [ ! -L "$workdir" ] || fail 'mktemp did not create a private directory'
physical=$(CDPATH= cd -P "$workdir" && pwd -P) || fail 'cannot resolve temporary directory'
[ "$physical" = "$workdir" ] || fail 'temporary directory resolved outside its expected path'

https_download() {
    curl --proto '=https' --proto-redir '=https' --tlsv1.2 --fail --location --silent --show-error --output "$2" "$1"
}

if [ "$rustup_missing" -eq 1 ]; then
    printf 'Downloading and verifying the official Rustup installer.\n'
    https_download "$RUSTUP_URL" "$workdir/rustup-init" || fail 'Rustup download failed'
    https_download "$RUSTUP_URL.sha256" "$workdir/rustup-init.sha256" || fail 'Rustup SHA-256 download failed; installer was not executed'
    expected=
    ignored=
    # Read only the digest, ignoring the filename; accept tabs, CRLF, and no final newline.
    IFS="$(printf ' \t\r')" read -r expected ignored < "$workdir/rustup-init.sha256" || [ -n "$expected" ] || fail 'empty Rustup SHA-256 file'
    [ "${#expected}" -eq 64 ] || fail 'invalid Rustup SHA-256 length; installer was not executed'
    case $expected in *[!0-9a-fA-F]*) fail 'invalid Rustup SHA-256; installer was not executed' ;; esac
    case $checksum_tool in
        sha256sum) actual=$(sha256sum "$workdir/rustup-init") || fail 'cannot hash Rustup installer' ;;
        shasum) actual=$(shasum -a 256 "$workdir/rustup-init") || fail 'cannot hash Rustup installer' ;;
    esac
    actual=${actual%% *}
    expected=$(printf '%s' "$expected" | tr 'A-F' 'a-f')
    [ "$actual" = "$expected" ] || fail 'Rustup SHA-256 mismatch; installer was not executed'
    chmod 700 "$workdir/rustup-init" || fail 'cannot make the verified Rustup installer executable'
    "$workdir/rustup-init" -y --no-modify-path --default-toolchain none --profile minimal || fail 'Rustup initialization failed'
    [ -x "$rustup_cmd" ] && [ -x "$cargo_cmd" ] || fail 'Rustup did not create the expected user-local proxies'
fi

if [ "$pinned_missing" -eq 1 ]; then
    printf 'Installing Rust %s without changing the default toolchain.\n' "$RUST_VERSION"
    "$rustup_cmd" toolchain install "$RUST_VERSION" --profile minimal || fail "Rust $RUST_VERSION installation failed"
fi
PATH=$cargo_home/bin:$PATH
export PATH
printf 'Fetching Yuz ref %s and building from source.\n' "$ref"
checkout=$workdir/checkout
git init -q "$checkout" || fail 'cannot initialize temporary checkout'
git -C "$checkout" remote add origin "$REPOSITORY" || fail 'cannot configure the fixed Yuz repository'
git -C "$checkout" fetch --depth 1 origin "$ref" || fail "cannot fetch Yuz ref $ref"
git -C "$checkout" checkout --detach FETCH_HEAD || fail 'cannot check out FETCH_HEAD'
"$cargo_cmd" +"$RUST_VERSION" install --path "$checkout" --locked --force --root "$prefix" || fail 'Yuz source build/install failed'
[ -x "$prefix/bin/yuz" ] || fail 'Cargo completed without installing bin/yuz'
"$prefix/bin/yuz" --version || fail 'installed Yuz failed its version check'

# Emit a literal shell word, including apostrophes, without eval or interpolation.
shell_quote() {
    rest=$1
    printf '%s' "'"
    while :; do
        case $rest in
            *"'"*)
                printf '%s' "${rest%%\'*}" "'\\''"
                rest=${rest#*\'}
                ;;
            *) printf "%s'" "$rest"; break ;;
        esac
    done
}

quoted_bin=$(shell_quote "$prefix/bin")
if [ "$update_path" -eq 1 ]; then
    # Quoting the literal prefix also makes glob characters literal in the case arm.
    profile_entry="case \":\$PATH:\" in *:$quoted_bin:*) ;; *) export PATH=$quoted_bin:\"\$PATH\" ;; esac"
    already_present=0
    if [ -f "$profile" ]; then
        if grep -F -x -q "$profile_entry" "$profile"; then
            already_present=1
        else
            grep_status=$?
            [ "$grep_status" -eq 1 ] || fail 'cannot read ~/.profile; Yuz is installed, but PATH was not updated'
        fi
    fi
    if [ "$already_present" -eq 0 ]; then
        # Recheck after a potentially long build; never follow a changed symlink.
        [ ! -L "$profile" ] || fail '~/.profile became a symlink; Yuz is installed, but PATH was not updated'
        if [ -e "$profile" ]; then
            [ -f "$profile" ] && [ -w "$profile" ] || fail '~/.profile is not safely writable; Yuz is installed, but PATH was not updated'
        fi
        printf '\n%s\n' "$profile_entry" >> "$profile" || fail 'cannot append to ~/.profile; Yuz is installed, but PATH was not updated'
    fi
    printf 'Installed: %s/bin/yuz\nOpen a new terminal (or load ~/.profile) to use yuz.\n' "$prefix"
else
    printf 'Installed: %s/bin/yuz\nPATH unchanged. Add %s to your shell PATH.\n' "$prefix" "$quoted_bin"
fi
