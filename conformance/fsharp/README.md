# F# conformance

This directory holds the F# grammar of [ADR 0117](../../docs/adr/0117-fsharp-conformance.md) and the files that check it against the tests of the F# compiler, on the path of the grammar interpreter ([ADR 0114](../../docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md)).

## Files

| Path | What it is |
| --- | --- |
| `FSharp.hpeg` | The grammar of F# 10.0, with the start rule `ImplementationFile` and the entry `SignatureFile` |
| `SOURCE` | The repository, tag, commit, archive SHA-256 and license of the tests, read by `scripts/fetch-conformance.sh` |
| `manifest.tsv` | The inputs: path, `accept` or `reject`, entry, group (the extension) |
| `golden/make-manifest.sh` | Makes `manifest.tsv` with the reference parser |
| `golden/too-large.txt` | The inputs that `make-manifest.sh` leaves out because the interpreter cannot parse them in 3 GB |
| `golden/Oracle/` | The reference parser: `FSharpChecker.ParseFile` of FSharp.Compiler.Service |
| `cases/` | The boundary inputs of [ADR 0117](../../docs/adr/0117-fsharp-conformance.md) |

## The reference parser

`golden/make-manifest.sh SRC OUT [DETAILS]` takes every `.fs`, `.fsi` and `.fsx` file under `tests/` of the archive in `SOURCE`, leaves out the files with `#light "off"` or `#indent "off"`, and parses each one with `FSharpChecker.ParseFile`.
An input is `accept` when `ParseHadErrors` is false and `reject` when it is true.
Inputs whose parse crashed or took more than 60 seconds are left out, and the script writes the counts of the excluded inputs by reason to the standard error.
The six inputs of `golden/too-large.txt` are left out too, with the reason `too-large`: the grammar interpreter needs more than 3 GB of memory for each of them (see the results below), and the runner of the CI job `conformance-languages` stopped on them.

The package is FSharp.Compiler.Service 43.13.405 on .NET 10.
`eng/Versions.props` at the tag says 43.13.403, but that version is not on NuGet; 43.13.405 is the package of the same release line whose version matches the tag.
Each input is parsed alone, as the only and last file of an executable (`SourceFiles = [| path |]`, `IsExe = true`, and `IsInteractive` for `.fsx`).
Without `IsExe`, every `.fs` file without a `namespace` or `module` declaration is an error (FS0222), which is about the place of a file in a project and not about its syntax.

The workflow `.github/workflows/golden-fsharp.yml` runs the script on a push to the branch `golden/fsharp`, runs it twice and compares the two manifests ([ADR 0114](../../docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md) I5), and uploads the manifest as an artifact.
The two manifests of run 48254503460 (commit 239f0f8) were the same ([ADR 0114](../../docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md) T5).

## The CST shape

A `.cst.json` file of `cases/` holds the value of `peg-hs parse --interpret --format json` reduced by `scripts/conformance-languages.sh`: `{type, kind, children}` objects of the rule and error nodes.
The reduction drops the ranges, the labels and every token, so the whitespace and the comments (trivia tokens) go too.

## Results

The job `conformance-languages` of CI runs `scripts/conformance-languages.sh fsharp` on every input of `manifest.tsv`, and the records are in `docs/conformance/fsharp/`.

Before that job, an interim measurement (run 48261484975, with the grammar interpreter of the released peg-hs `v0.1.0-rc9`, a limit of 120 seconds and 3 GB of virtual memory for each parse) measured the grammar at commit a94291a on the 5810 inputs of `manifest.tsv`.

| Group | accept | accept → 0 | % | reject | reject → 1 | % |
| --- | --- | --- | --- | --- | --- | --- |
| fs | 4289 | 4143 | 96.6 | 630 | 497 | 78.9 |
| fsi | 123 | 116 | 94.3 | 13 | 13 | 100.0 |
| fsx | 684 | 639 | 93.4 | 71 | 58 | 81.7 |
| all | 5096 | 4898 | 96.1 | 714 | 568 | 79.6 |

Six `accept` inputs ended with status 251, which is the memory limit: the large generated files `LargeSequential-maxtested.fs`, `ComparersRegression.fs`, `Trimming/Program.fs`, and the `.fsx` files of `core/libtest`, `core/printf` and `TestCasesForGenerationRoundTrip/libtest.fsx`.

The main causes of the 192 `accept` inputs that returned 1 are the following.

1. Undentation. F# lets a closing bracket and what follows it sit left of the column of the enclosing context (`], [` in `MapSourceRootsTests.fs`), and it measures the offside line from the start of a multi-line token, while `_col` after a triple-quoted string is its end column (`GenericAttributeAbbreviations.fs`). The grammar has neither relaxation.
2. Inputs that are not UTF-8. peg-hs reads UTF-8 only, and FCS reads UTF-16 and Latin-1 files too (`EntryPointAndAssemblyCulture.fs`, `kanji-unicode-utf16.fs`).
3. The from-end index `^1` in slices (`arr.[*, ^1..^0]` in `Array2Module.fs`).
4. `inherit T() with` members in a class body (`staticMembers-class.fs`), and the `#if` lines inside an expression of a signature file (`NestedIfElseEndifSignatureFile.fsi`).
5. Rare forms: active patterns and `private` in pattern arms, `namespace rec` alone, `((): / a)`.

The `reject` inputs that returned 0 come mostly from `tests/service/data/SyntaxTree` (74 of 146), which holds inputs with deliberate recovery errors that the grammar does not check: an unfinished expression at the end of a block, a misplaced keyword the grammar reads as an identifier, and the range checks of byte characters and strings.
