# Yuz for Visual Studio Code

Language support for the [Yuz](../../) programming language.

## Features

- TextMate syntax highlighting (nested block comments, strings/chars, numbers, keywords, built-in types and functions, declarations, calls).
- Language configuration (comments, brackets, auto-closing pairs, indentation, folding markers) and snippets.
- Language Server powered by the compiler itself (`yuz lsp`):
  - live diagnostics from the lexer, parser, type checker and project/module loader (including `yuz.toml` local path packages)
  - completion (keywords, built-in types, standard-library globals, locals in scope, top-level declarations, imports, members of structs/interfaces/enums/built-in collections, `use` paths)
  - hover (signatures, inferred local types, members, standard-library docs, keyword/type help)
  - go to definition (same file, imported declarations and modules)
  - find references and rename (symbol-aware, with prepare-rename validation)
  - document outline / symbols
  - semantic tokens
  - document formatting

## Requirements

Build the `yuz` compiler with the LSP subcommand (this repository):

```sh
cargo build --release
```

The extension looks for the server in this order:

1. `yuz.serverPath` setting (file path or command).
2. `<workspace>/target/release/yuz(.exe)` and `<workspace>/target/debug/yuz(.exe)`, checking that `--help` lists `lsp`.
3. `yuz` on `PATH`.

You can also point `yuz.serverPath` at a wrapper script that runs `yuz lsp`.

## Settings

| Setting | Default | Description |
| --- | --- | --- |
| `yuz.serverPath` | `""` | Path/command of the `yuz` executable providing `yuz lsp`. |
| `yuz.trace.server` | `"off"` | LSP trace level: `off`, `messages`, or `verbose`. |

Run **Yuz: Restart Language Server** after rebuilding the compiler.

## Development

```sh
cd editors/vscode
npm install
npm run build     # bundles src/extension.js -> dist/extension.js
npm run package   # builds yuz-language.vsix
```

Install the packaged extension:

```sh
code --install-extension editors/vscode/yuz-language.vsix
```

CI packages the extension and uploads `yuz-language.vsix` as an artifact.
