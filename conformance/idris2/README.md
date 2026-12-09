# Idris 2 conformance

`Idris2.hpeg` is a PEG grammar for the source language of Idris 2 v0.8.0. It follows root [ADR 0114](../../docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md) (the shared rules) and root [ADR 0119](../../docs/adr/0119-idris-2-conformance.md) (Idris 2). The tests of the reference compiler say which files the grammar must accept and which it must reject. `manifest.tsv` records that judgement for each file.

## Files

| Path | Content |
| --- | --- |
| `Idris2.hpeg` | The grammar. It uses only predicates that `peg-hs parse --interpret` evaluates (integer literals, `_col`, `Int` parameters, `+` and `-`) |
| `SOURCE` | The upstream archive: URL, tag, commit, sha256 and license |
| `golden/make-manifest.sh` | Runs the reference compiler over every `tests/**/*.idr` and writes `manifest.tsv` |
| `manifest.tsv` | One row per file: path, `accept` or `reject`, `-`, group (the second path component, or `root` for `tests/Main.idr`). The rows are sorted with `LC_ALL=C` |
| `cases/` | The boundary inputs of [ADR 0119](../../docs/adr/0119-idris-2-conformance.md), named `adr0119_i<n>_<content>.<accept\|reject>.idr` |

## How the manifest is made

The workflow `.github/workflows/golden-idris2.yml` runs on a push to `golden/idris2`. It builds idris2 v0.8.0 with Chez Scheme and fetches the archive in `SOURCE`. Then it runs `make-manifest.sh` and uploads `manifest.tsv` as the artifact `idris2-manifest`. The committed `manifest.tsv` is that artifact, downloaded with `gh run download`.

`make-manifest.sh` checks each file in its test directory (the nearest directory above it with a `run` file) after it removes `build/`:

```
idris2 --no-banner --console-width 0 --no-color --timing 2 \
       -p contrib -p network -p test -p linear --check FILE
```

The verdict comes from the timing lines, not from the texts of the error messages. `ProcessIdr.processMod` prints `Parsing FILE` around `runParser`. It prints `Reading imports` only after `runParser` returned `Right`, so the pair of lines means that the whole file was parsed. Between the two steps, `processMod` checks that the module name matches the file name. A file that fails only that check was also parsed, so it is counted as accepted. A file with `Parsing FILE` and neither of these is rejected. A file that was never parsed (a missing import, or an imported module that failed) is rejected when the output has `Couldn't parse` or `Parse error`; otherwise it is left out as not reached. The run on CI had 1252 candidates and left out 35 as not reached. Two runs on CI (48256583238 and 48259464063) gave the same verdicts, apart from the 15 module-name files that the first run counted as rejected before the classifier was corrected. The workflow runs `make-manifest.sh` twice and compares the two manifests with `cmp` ([ADR 0114](../../docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md) I5). In run 48291529729 (commit 1df7d09) the two manifests were the same, and byte-identical to the committed `manifest.tsv` ([ADR 0114](../../docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md) T5).

## Results

The run uses `peg-hs parse --interpret --format json` on each file. Exit status 0 means accept and 1 means reject.

| Set | Files | Agree with the manifest | Rate |
| --- | --- | --- | --- |
| accept | 1155 | 1155 | 100.00% |
| reject | 62 | 62 | 100.00% |

All ten files in `cases/` give the expected result. `--ignore-predicates` prints no warnings.

The failures fixed during the iteration show where the grammar was weakest:

1. Ordered choice inside `Keyword`: `'in'` matched the start of `interface`, `infixl` and `infixr`, and `'auto'` the start of `autobind`, so these words were read as identifiers. Example: `tests/idris2/reg/reg058/Issue3654.idr`.
2. A `_` left-hand side in a nested `with` takes over the `with` arguments of the outer clause, so it is written with fewer `|` arguments. Example: `tests/idris2/with/with006/SparseWith.idr`.
3. Block comments: `{-}` opens a comment and does not close it, and an unclosed comment runs to the end of the file. Examples: `tests/typedd-book/chapter09/RemoveElem.idr`, `tests/idris2/basic/basic067/unclosed1.idr`.
4. `--` inside a block comment starts a line comment, so `{-` in that line does not nest. Example: `tests/idris2/basic/basic037/Comments.idr`.
5. After `constructor` in an interface, a capitalised name is required (`mustWork`); the parser does not retry the line as a declaration. Example: `tests/idris2/error/perror008/Issue710f.idr`.

The reject set is small (62 files). 53 of them are in `tests/idris2/error/perror*`. The grammar is likely to accept some inputs that idris2 rejects through `commit` and `mustWork`, and the manifest cannot show that.

## Context-sensitive features

| Feature | How the grammar expresses it |
| --- | --- |
| Layout blocks | `Block(k)`, `BlockAfter(m, k)` and `NonEmptyBlockAfter(m, k)` pass the column of the first entry as `c`. Each entry starts at `&{ _col == c }`, and `Cont(i)` (`&{ _col > i }`) and `AtEnd(i)` follow `continue` and `atEnd` of the parser. `Item(k, c)` dispatches on an integer `k` that names the kind of entry |
| `with` argument count | The code `k = 100 * (p + 1) + n` carries the number of `with` arguments `n` and that of the outer clause `p`. `WithStart` enumerates `n` from 0 to 4, because the interpreter has no multiplication |
| `#` strings | `StrOpen(n, i)` counts the opening `#`s, and `Hashes(n)` matches the same number at the close and in `\#{`. Multiline strings need `"""` and a newline |
| Nested comments | `BlockComment` recurses, skips strings and character literals, and treats `--` as a line comment |
| Operators | Any run of operator characters that is not reserved is an operator. Fixity declarations do not change the parse, as in idris2 |

## CST shape check

`cases/adr0119_i3_do_continuation.accept.cst.json` holds the CST of the I3 case reduced by `scripts/conformance-languages.sh` to `{type, kind, children}` objects of the rule and error nodes. Tokens, whitespace, comments and ranges are dropped.
