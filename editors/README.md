# Editor grammars of peg-hs

Syntax highlighting for `.hpeg` grammars, generated from `packages/peg-grammar/grammar/Peg.hpeg` by `peg-hs highlight`
([ADR 0124](https://github.com/tett23/peg-hs/blob/main/docs/adr/0124-generate-highlighting-definitions.md),
[ADR 0143](https://github.com/tett23/peg-hs/blob/main/docs/adr/0143-extend-highlighting-for-self-hosted-grammar.md)).
Releases carry them in `peg-hs-editors-<version>.tar.gz`, and under `editors/` in the archives of the executable
([ADR 0073](https://github.com/tett23/peg-hs/blob/main/docs/adr/0073-editor-grammars-in-releases.md)).

- `textmate/hpeg.tmLanguage.json`: the TextMate grammar, scope `source.hpeg`, for editors that read TextMate grammars.
- `tree-sitter-hpeg/`: the lexical tree-sitter grammar, with the generated parser in `src/` and the queries in `queries/`.
  Neovim and Helix build the parser from `src/parser.c` and `src/scanner.c`; the tree-sitter CLI and Node.js are not needed.

The Haskell of a grammar (verbatim blocks and actions) is highlighted by the editor's Haskell grammar.

## Regenerating

```sh
peg-hs highlight packages/peg-grammar/grammar/Peg.hpeg --name hpeg --format textmate -o editors/textmate/hpeg.tmLanguage.json
cp editors/textmate/hpeg.tmLanguage.json editors/vscode/syntaxes/hpeg.tmLanguage.json
peg-hs highlight packages/peg-grammar/grammar/Peg.hpeg --name hpeg --format tree-sitter -o editors/tree-sitter-hpeg
(cd editors/tree-sitter-hpeg && tree-sitter generate)
```

## Setting up an editor

The section Editors of the README of peg-hs has the settings for VS Code, Neovim and Helix, with the language server `peg-hs lsp`:
https://github.com/tett23/peg-hs#editors

Where those settings name `/path/to/peg-hs/editors/tree-sitter-hpeg`, use the `tree-sitter-hpeg/` of this directory.
For Helix, copy `highlights.scm` and `injections.scm` of `tree-sitter-hpeg/queries/` to `runtime/queries/hpeg/`.
