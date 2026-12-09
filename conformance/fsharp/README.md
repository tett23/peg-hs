# F# conformance

This directory holds the F# grammar of ADR 0117 and the files that check it against the tests of the F# compiler, on the path of the grammar interpreter (ADR 0114).

## Files

| Path | What it is |
| --- | --- |
| `FSharp.hpeg` | The grammar of F# 10.0, with the start rule `ImplementationFile` and the entry `SignatureFile` |
| `SOURCE` | The repository, tag, commit, archive SHA-256 and license of the tests |
| `manifest.tsv` | The inputs: path, `accept` or `reject`, entry, group (the extension) |
| `golden/make-manifest.sh` | Makes `manifest.tsv` with the reference parser |
| `golden/measure.sh` | Parses every input of the manifest with the grammar on the interpreter |
| `golden/Oracle/` | The reference parser: `FSharpChecker.ParseFile` of FSharp.Compiler.Service |
| `cases/` | The boundary inputs of ADR 0117 |
| `cst-shape.jq` | The reduction of the JSON output to the CST shape that the `.cst.json` files hold |

## The reference parser

`golden/make-manifest.sh SRC OUT [DETAILS]` takes every `.fs`, `.fsi` and `.fsx` file under `tests/` of the archive in `SOURCE`, leaves out the files with `#light "off"` or `#indent "off"`, and parses each one with `FSharpChecker.ParseFile`.
An input is `accept` when `ParseHadErrors` is false and `reject` when it is true.
Inputs whose parse crashed or took more than 60 seconds are left out, and the script writes the counts of the excluded inputs by reason to the standard error.

The package is FSharp.Compiler.Service 43.13.405 on .NET 10.
`eng/Versions.props` at the tag says 43.13.403, but that version is not on NuGet; 43.13.405 is the package of the same release line whose version matches the tag.
Each input is parsed alone, as the only and last file of an executable (`SourceFiles = [| path |]`, `IsExe = true`, and `IsInteractive` for `.fsx`).
Without `IsExe`, every `.fs` file without a `namespace` or `module` declaration is an error (FS0222), which is about the place of a file in a project and not about its syntax.

The workflow `.github/workflows/golden-fsharp.yml` runs the script on a push to the branch `golden/fsharp`, runs it twice and compares the two manifests (ADR 0114 I5), and uploads the manifest as an artifact.

## The CST shape

`cst-shape.jq` reduces the value of `peg-hs parse --interpret --format json` to `{kind, children}` objects of the rule nodes.
It drops the ranges, the labels and every token, so the whitespace and the comments (trivia tokens) go too.

```sh
peg-hs parse --interpret --format json FSharp.hpeg cases/adr0117_i4_type_application.accept.fs | jq -c -f cst-shape.jq
```

## Results

The job `measure` of the same workflow runs on a push to the branch `measure/fsharp`.
It parses every input of `manifest.tsv` with `golden/measure.sh`, on the grammar interpreter of the released peg-hs `v0.1.0-rc9` (x86_64 Linux), and uploads one line per input: the exit status, the path, the expectation, and for an `accept` input that returned 1, the expected set of the first syntax error.
Each parse has a limit of 120 seconds and 3 GB of virtual memory.
The script stands in for the measurement of ADR 0114 until `scripts/conformance-languages.sh` is on main.

Run 48261484975 measured the grammar at commit a94291a on the 5810 inputs of `manifest.tsv`.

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
