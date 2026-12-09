# F# conformance

This directory holds the F# grammar of ADR 0117 and the files that check it against the tests of the F# compiler, on the path of the grammar interpreter (ADR 0114).

## Files

| Path | What it is |
| --- | --- |
| `FSharp.hpeg` | The grammar of F# 10.0, with the start rule `ImplementationFile` and the entry `SignatureFile` |
| `SOURCE` | The repository, tag, commit, archive SHA-256 and license of the tests |
| `manifest.tsv` | The inputs: path, `accept` or `reject`, entry, group (the extension) |
| `golden/make-manifest.sh` | Makes `manifest.tsv` with the reference parser |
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

RESULTS
