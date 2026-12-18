# Yuz

## Build

```sh
cargo build --release
```

## Run

```sh
cargo run -- run examples/hello.yuz
```

## Test

```sh
cargo test --locked
```

## License

[MIT](LICENSE)

## Optional linked LLVM

Set `YUZ_LLVM_PREFIX` to an LLVM 23.1.8 build/install prefix, then run:

```sh
cargo build --release --features llvm-static
```

This enables the existing tiered JIT without an external LLVM runtime library. Full-language JIT and final standalone delivery are still in development.
