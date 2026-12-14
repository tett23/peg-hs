# Contributing to peg-hs

This document describes how peg-hs is developed.
The Japanese version ([CONTRIBUTING.ja.md](CONTRIBUTING.ja.md)) is canonical.
This English version is a translation; where the two differ, the Japanese version applies.

The release candidates of peg-hs are distributed through GitHub [Releases](https://github.com/tett23/peg-hs/releases), which has the latest one.
peg-hs is not yet published on Hackage.
It goes to Hackage from `v0.1.0`, once rc is dropped ([ADR 0044](docs/adr/0044-release-v0-1-0.md), [ADR 0058](docs/adr/0058-no-hackage-candidates-for-pre-releases.md)).

## Development environment

Use the compiler and build tool versions that ghcup marks as recommended ([ADR 0013](docs/adr/0013-roadmap-toolchain-memo.md)).
They are currently GHC 9.10.3 and cabal-install 3.16.1.0.
`cabal.project` pins the compiler with `with-compiler: ghc-9.10.3`.

```sh
ghcup install ghc 9.10.3
ghcup install cabal 3.16.1.0
```

ghcup's default `cabal` may have moved to a newer version.
ghcup also installs an executable per version (`cabal-3.16.1.0`), so if the default has moved, read `cabal` in the commands of this document as `cabal-3.16.1.0`.
If you use [mise](https://mise.jdx.dev/), the repository's `mise.toml` puts ghcup's `~/.ghcup/bin` on the project's `PATH`.

The packages support GHC 9.10, 9.12 and 9.14 ([ADR 0045](docs/adr/0045-fixes-before-v0-1-0.md)).
CI checks only the version that ghcup marks as recommended (9.10.3), and the `tested-with` field of each `.cabal` file names only that version.
CI checked 9.12 and 9.14 up to v0.1.0-rc2, and no longer does because of its limits on running time ([ADR 0057](docs/adr/0057-recommended-ghc-only.md)).
For development, 9.10.3 alone is enough.
To check 9.12 or 9.14, install that GHC and name it, as in `cabal build -w ghc-9.14.1 all`.
When the recommended version changes, change `with-compiler` in `cabal.project`, `GHC_VERSION` in CI and `tested-with` of each `.cabal` file in one commit.

After cloning, install [adr-guard](https://github.com/tett23/adr-guard) and enable the git hooks.
adr-guard is a tool that checks that committed ADRs and benchmark records have not changed (see "ADRs and adr-guard").

```sh
cargo install --git https://github.com/tett23/adr-guard --tag v0.14.0
git config core.hooksPath .githooks
```

`git config core.hooksPath .githooks` is needed in every clone.
Keep the version of adr-guard the same as the one in CI (`.github/workflows/adr.yml`) ([ADR 0127](docs/adr/0127-update-adr-guard-to-v0.14.0.md)).

The tests of the editor grammars (see "Tests of the editor grammars") need the LTS version of Node.

## Building and testing

To build every package and run every test, run the following at the root of the repository.
The conformance tests, the fuzzing and a test of peg-cli read the data of the conformance tests, which is not committed; the first line fetches it into `conformance/data/` (see "Data of the conformance tests").

```sh
for lang in json toml lua commonmark; do scripts/fetch-conformance.sh "$lang"; done
cabal build all
cabal test all
```

Test suites run their tests in parallel.
Each test therefore uses files and directories that no other test uses ([ADR 0039](docs/adr/0039-faster-ci.md)).

The slowest suite, peg-grammar-test, takes the option `--shard i/n` to run only the i-th of n parts ([ADR 0042](docs/adr/0042-shard-peg-grammar-test.md)).
CI uses it to split the suite into three jobs.

```sh
cabal test peg-grammar --test-options='--shard 1/3'
```

To keep the parts about the same length, a property test of 300 cases or more that takes 10 seconds or more in CI is split into several tests with `chunkedProperty` in `packages/peg-grammar/test/Shard.hs`.
A property left as one test would make only the part that contains it longer.

Some tests read files outside their package (the grammars of other packages, `editors/test` and so on).
A package unpacked from its source tarball (sdist) does not have those files.
These tests then do not fail; they skip and report the reason in a line starting with `skipped:` ([ADR 0046](docs/adr/0046-docs-cli-and-ci-before-v0-1-0.md)).
The `sdist` jobs of CI count and print these lines.
A new test that reads outside its package skips in the same way.

Every exposed module of the four published libraries (peg-runtime, peg-grammar, peg-codegen and peg-lsp) is fully documented with Haddock ([ADR 0044](docs/adr/0044-release-v0-1-0.md)).
To run the check of CI locally, run the following.
It fails if a module is below 100% coverage.

```sh
cabal haddock peg-runtime peg-grammar peg-codegen peg-lsp 2>&1 | scripts/haddock-coverage.sh
```

The CommonMark conformance test takes options for inspecting its results.
`--show N` prints the input, the expected output and the actual output of example N, `--report FILE` writes the results per section as Markdown, and `--accept` records the examples that pass now.
It reads the spec that `scripts/fetch-conformance.sh commonmark` fetches.

```sh
scripts/fetch-conformance.sh commonmark
cd conformance && $(cabal list-bin peg-conformance:test:commonmark-conformance) --show 5
```

## Regenerating generated files

Generated modules are committed to the repository.
They are the codegen fixtures, the parsers generated from the grammars of the conformance tests, the self-hosted parser of the notation, the variants without labels, and the JSON grammar with the labels that `peg-hs label` inserts ([ADR 0054](docs/adr/0054-automatic-label-insertion.md)).
The tests check that the committed files match the generator's current output.
After changing the generator or a grammar, regenerate them:

```sh
scripts/regen-fixtures.sh
```

If the default `cabal` has moved, name the `cabal` to use, as in `CABAL=cabal-3.16.1.0 scripts/regen-fixtures.sh`.
At the end, the script runs `scripts/embed-runtime.py`, which rewrites the sources of peg-runtime that `peg-hs parse` uses (`packages/peg-cli/app/Embedded.hs`) ([ADR 0036](docs/adr/0036-parse-command.md)).
Run the script also after changing the sources of peg-runtime.
If `Embedded.hs` is out of date, the tests of peg-cli fail.

The parser of the notation is generated from the notation's own grammar, `packages/peg-grammar/grammar/Peg.hpeg` ([ADR 0027](docs/adr/0027-switch-to-self-hosted-parser.md)).
To add a construct to the notation and use it in `Peg.hpeg` itself, regenerate twice.
The current generator cannot read the construct, so changing both at once leaves `Peg.hpeg` impossible to generate.

1. Add the rules that accept the construct to `Peg.hpeg` without using it, and regenerate with `scripts/regen-fixtures.sh`
2. Use the construct in `Peg.hpeg`, and run `scripts/regen-fixtures.sh` again with the new generator

Grammars of the repository are committed formatted with `peg-hs fmt` ([ADR 0032](docs/adr/0032-grammar-formatter.md)).
They have no warnings of `peg-hs lint` either ([ADR 0033](docs/adr/0033-grammar-linter.md)).
Without arguments, both take every `.hpeg` file under the current directory.
CI runs these two at the root of the repository:

```sh
$(cabal list-bin exe:peg-hs) fmt --check
$(cabal list-bin exe:peg-hs) lint
```

The expected output of the Lua conformance test is made with the reference implementation, Lua 5.5.1.
Lua 5.5.1 is needed only to regenerate it.

```sh
conformance/lua/golden/regen.sh
```

## ADRs and adr-guard

Changes to peg-hs start from an ADR (Architecture Decision Record), which records a design decision.
ADRs live in `docs/adr/`.

### Writing an ADR

- Write an ADR before implementing. Features and specification changes without an ADR are not accepted
- Name the file `NNNN-kebab-case.md`, where `NNNN` is the next number after the existing ADRs and the rest is an English name that tells what it is about
- Write ADRs in Japanese. Set the status line to `Status: proposed`
- Include the following sections. Add a section for changes to data structures or algorithms, and for anything worth keeping as a record of the discussion

```
# ADR NNNN: Title

Status: proposed

## 文脈 (context)

## 実装すること (what to implement)

## 実装しないこと (what not to implement)

## テスト設計 (test design)

## トレードオフ (trade-offs)
```

### Review and adoption

- Do not commit a new ADR; it is reviewed first
- Once adopted, commit it with `Status: proposed` first, and change its status to `accepted` in a later commit. adr-guard rejects a new ADR committed with any other status ([ADR 0100](docs/adr/0100-adr-guard-v0.13.1.md))
- An ADR that is adopted but not yet implemented (for example, when its implementation is split into several pull requests) gets the status `accepted-pending`, and its status is changed to `accepted` when the implementation is done. `adr-guard unimplemented` lists the ADRs whose status is `accepted-pending` ([ADR 0060](docs/adr/0060-adr-guard-v0.8.3.md), [ADR 0100](docs/adr/0100-adr-guard-v0.13.1.md))
- When adopting an ADR that changes the notation, update both `docs/syntax.md` and `docs/syntax.en.md` in the same commit, and add the ADR to the lists of reflected ADRs at their tops
- When an ADR changes the specification, update the specification (both the English version `docs/specifications.md` and the Japanese version `docs/specifications.ja.md`) and the README (both the English and the Japanese version) at the same time, in the same pull request. These four must always be up to date on main ([ADR 0106](docs/adr/0106-english-specification-with-a-japanese-translation.md))
- When the way of development changes, update this document (both the Japanese and the English version) at the same time

### Committed ADRs do not change

- A committed ADR cannot be changed, except for its status line and changes to links only (adding or removing a link, or changing its target). adr-guard checks this in the pre-commit hook and in the `adr` job of CI
- An ADR has exactly one status line, a line starting with `Status:`. adr-guard rejects an ADR with no status line or with two or more ([ADR 0043](docs/adr/0043-adr-guard-v0.8.0.md))
- The status line has the form `Status: <token>`, where the token is `proposed`, `accepted`, `accepted-pending`, `rejected`, `discarded`, `deprecated`, or `superseded [<JSON array of changes>]`. A change is written as `{"by":[<paths of the amending ADRs from the repository root>],"part":<name of the changed part or null>}` ([ADR 0100](docs/adr/0100-adr-guard-v0.13.1.md))
- The pre-commit hook and the `adr` job of CI check the state transitions of status lines (from `proposed` to `accepted`, from `accepted` to `superseded`, and so on). `--allow-status`, `ADR_GUARD_ALLOW` and the commit trailer do not exempt a change from this check ([ADR 0100](docs/adr/0100-adr-guard-v0.13.1.md))
- To change a decision, write a new ADR with the change. Rewrite the status line of the original ADR as `Status: superseded [{"by":["docs/adr/NNNN-....md"],"part":"<the changed part>"}]`
- To discard an ADR, set its status to `discarded` and write the reason in both versions of the specification (`docs/specifications.md` and `docs/specifications.ja.md`)
- When an implementation could not follow its ADR, or took a different form, write an ADR that records it (for example [ADR 0015](docs/adr/0015-implementation-deviations.md), [ADR 0025](docs/adr/0025-lua-toml-implementation-deviations.md), [ADR 0029](docs/adr/0029-label-safety-implementation-deviations.md))

### Links to ADRs

A reference to an ADR (`ADR 0001`) in a document (`.md`) links to the file of the ADR.
adr-guard checks that the links are there.
After writing an ADR and after updating documents, run the following at the root of the repository to turn references without a link into links.

```sh
adr-guard links --fix
adr-guard links
```

When `adr-guard links` exits with 0, every reference has its link.

A reference to an ADR of another repository (such as `golem-parser ADR 0002` of Golem) is an external link whose text includes the qualifier (`golem-parser`): `[golem-parser ADR 0002](https://github.com/tett23/golem/blob/main/docs/golem-parser/adr/0002-parser-on-peg-hs.md)`.
adr-guard takes a qualifier containing `-` as a module of this repository, and reports a reference whose module has no ADR directory and a qualifier left outside the link ([ADR 0076](docs/adr/0076-adr-guard-v0.10.0.md)).

### Records that do not change

Benchmark records (`docs/benchmarks/`), conformance snapshots (`docs/conformance/`) and the records of the hand checks of the language server (`docs/editors/`) do not change after they are committed.
New results are added as new files.
Of these, adr-guard rejects changes only to `docs/benchmarks/`, adding links included ([ADR 0043](docs/adr/0043-adr-guard-v0.8.0.md)).
It does not check `docs/conformance/` and `docs/editors/`, so reviews check them.

## Rules of implementation

### Tests first

- Write the tests of the ADR's test design first, see them fail, then implement
- For a change that cannot be tested automatically (a setting, for example), write how to check it in the ADR's test design, and check it by running it after implementing
- Do not write tests without a bound on their running time. Write complexity checks with inputs small enough that a regression fails within seconds; an input that takes exponential time must show up as a failure, not as a test that never ends

### Compatibility of peg-runtime and the PVP

The versions of the packages follow the PVP.
Generated modules import `Peg.Runtime.Internal`, an internal module of peg-runtime.
Users do not use `Peg.Runtime.Internal` directly, but a change to it can break modules that were already generated, so it is a major change under the PVP ([ADR 0046](docs/adr/0046-docs-cli-and-ci-before-v0-1-0.md)).

The header comment of a generated module names the range of peg-runtime versions that the module needs (in the form `peg-runtime >=0.1 && <0.2`).
The range is the constant `runtimeVersions` of `Peg.Codegen` in peg-codegen.
When a change to `Peg.Runtime.Internal` breaks compatibility with generated modules, raise the range and regenerate the generated files with `scripts/regen-fixtures.sh`.
The tests of peg-codegen check that the range matches the range of the dependency on peg-runtime in `peg-codegen.cabal`.

### Dependencies

- If something can be reimplemented easily and its license allows it, reimplement it instead of adding a dependency. When only part of it is needed, implementing that part is enough
- Give reimplemented code thorough tests, modelled on the tests of the original

### Data of the conformance tests

The test data taken from elsewhere is not committed ([ADR 0123](docs/adr/0123-fetch-conformance-data-instead-of-committing.md)).
`conformance/<language>/SOURCE` records the source, the version, the SHA-256 of the archive and the license, and `scripts/fetch-conformance.sh <language>` fetches the archive, checks it, and extracts it into `conformance/data/<language>/`, which Git ignores.
The archives are kept in `~/.cache/peg-hs-conformance`, so a second fetch does not use the network.
To change the data, change `SOURCE`, not the files under `conformance/data/`.
The one exception is the table of character references of WHATWG (`conformance/data/whatwg-entities/`), which stays committed with its `SOURCE` and `LICENSE`.

### Languages of the documents

- ADRs are written in Japanese
- The specification has an English version (`docs/specifications.md`) and a Japanese version (`docs/specifications.ja.md`). The English version is authoritative: when the two disagree, the Japanese version is fixed to match it. Links from ADRs to the specification point at the English version ([ADR 0106](docs/adr/0106-english-specification-with-a-japanese-translation.md))
- The notation guide has a Japanese version (`docs/syntax.md`) and an English version (`docs/syntax.en.md`)
- Haddock of public modules is written in English
- The `CHANGELOG.md` of each package and the release notes are written in English
- Update both the English and the Japanese version of the README and of this document, with the same content

## Writing commits

- Split commits by what they are about. An ADR, its implementation, tests and document updates are often separate commits
- Write the subject and the body of a commit in English ([ADR 0046](docs/adr/0046-docs-cli-and-ci-before-v0-1-0.md))
- Write the subject in the form `type(scope): description`. The type is `feat`, `fix`, `test`, `docs`, `refactor`, `ci` and so on, and the scope is where the change is (a package name, or a place such as `editors`, `conformance`, `adr` or `benchmarks`); it may be left out when the change spans several places
- End the subject with the related ADR numbers in the form `(ADR 0046)`

```
feat(cli): take --name=value in every option that takes a value (ADR 0046)
```

- Do not rebase main. The only exception is a secret, such as an API key, committed by mistake
- Branches may be rebased until they are merged. Always merge with `--no-ff`

## CI jobs

CI consists of thirteen workflows.
One of them, `.github/workflows/proofs.yml`, is a reusable workflow that checks the Lean proofs with `verification/check.sh`; `ci.yml`, `release.yml` and `nightly-proofs.yml` call it ([ADR 0109](docs/adr/0109-run-the-lean-proofs-nightly.md)).

`.github/workflows/ci.yml` runs on pushes to main and on pull requests.
A new push to a pull request stops the run of the previous push.

The first job, **changes**, decides with `scripts/ci-changes.mjs` whether the change needs the build and the tests ([ADR 0101](docs/adr/0101-run-ci-for-documents-that-tests-read.md)).
On a pull request it reads the diff from the merge base to the head; on a push to main, the diff from the commit before the push.
When every path in the diff is a document (a file under `docs/` or a `.md` file) and none of them is in the list of inputs, the build and test jobs are skipped.
The list of inputs holds the documents that a build or a test reads; it is now as follows (a `*` matches one name without a `/`).

- `docs/syntax.md`, `docs/syntax.en.md`, `README.md`, `README.ja.md`: tests read the syntax guide and the examples of the README
- `editors/README.md`: goes into the copy of the editor grammars
- `conformance/commonmark/tabs/*.md`: inputs of the CommonMark tab checks
- `docs/audits/2026-11-07-inj-module.hpeg.txt`: a test of peg-cli reads it
- `packages/*/CHANGELOG.md`: goes into the source archives of the packages
- `docs/budgets.md`: a test reads the values of the budgets ([ADR 0102](docs/adr/0102-judge-performance-budgets-in-ci.md))

A change that makes a test or a build read a document adds its path to the list of inputs in `scripts/ci-changes.mjs` in the same change.
A change that removes the test or the build that reads a path of the list removes the path from the list in the same change.
It also decides with `scripts/ci-changes.mjs --languages` whether the change needs the conformance tests of the languages: a change of a path under `conformance/` or `packages/`, of `scripts/conformance-languages.sh`, of `scripts/fetch-conformance.sh` or of `.github/workflows/ci.yml` needs them. Then it runs the tests of `scripts/fetch-conformance.sh` (`scripts/fetch-conformance.test.mjs`) ([ADR 0114](docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md)).
When the decision fails, the **changes** job and the **ci** job fail.
The **ci** job gathers the results of the other jobs and is the check that main requires ([ADR 0072](docs/adr/0072-required-checks-for-auto-merge.md)).

- **haskell**: builds every package, and checks the grammars of the repository with `peg-hs fmt --check` and `peg-hs lint`, that the six packages have one version (`python3 scripts/versions.py check`), and each package with `cabal check`
- **test-grammar-1, test-grammar-2, test-grammar-3**: run peg-grammar-test in parts, `--shard 1/3` to `--shard 3/3` ([ADR 0042](docs/adr/0042-shard-peg-grammar-test.md))
- **test-conformance**: fetches the data of JSON, TOML, Lua and CommonMark with `scripts/fetch-conformance.sh` (cached together, keyed by the four `SOURCE` files), and runs the conformance tests (Lua, TOML, JSON and CommonMark) and the complexity tests ([ADR 0123](docs/adr/0123-fetch-conformance-data-instead-of-committing.md))
- **test-packages**: fetches the data of JSON, which a test of peg-cli reads, and runs the tests of peg-cli, peg-lsp, peg-codegen, peg-runtime and peg-wasm
- **fuzz**: fetches the data of JSON, TOML and Lua, whose inputs are seeds, and runs the test suite `fuzz` of peg-codegen, the fuzzing of grammar loading and of the interpreter, with 2,000 cases of each property from the fixed seed `FUZZ_SEED` of `ci.yml`, after the cases of `packages/peg-codegen/test/fuzz/regressions/`. It stops after 30 minutes ([ADR 0121](docs/adr/0121-fuzzing-of-grammar-loading-and-the-interpreter.md))
- **haddock**: generates the Haddock of the five published libraries, and checks with `scripts/haddock-coverage.sh` that every exposed module is fully documented ([ADR 0044](docs/adr/0044-release-v0-1-0.md))
- **sdist-1** to **sdist-3**: each makes the sdists of the six published packages, and builds and tests them from the unpacked tarballs alone. Each runs a third of peg-grammar-test with `--shard i/3`, and `sdist-2` also runs the other four suites. Each prints the number of skipped tests and their reasons ([ADR 0046](docs/adr/0046-docs-cli-and-ci-before-v0-1-0.md), [ADR 0051](docs/adr/0051-shard-tests-from-source-tarballs.md))
- **hooks**: builds and runs the example of a package that uses peg-hooks (`examples/hooks/`) with `examples/hooks/test.sh`. It checks the builds after changing the grammar and without changes, an error of the grammar, a type error of an action, a module name other than `%module`, `cabal check` and `cabal sdist`. The first build builds Cabal and takes a while ([ADR 0085](docs/adr/0085-generate-modules-in-the-build-with-setup-hooks.md))
- **peghs-ubuntu-latest, peghs-macos-latest**: build libpeghs, the static and the dynamic library, with `scripts/build-peghs.sh`, and run the C tests of `packages/peg-clib/test/` with each (`scripts/test-peghs.sh`); they compare the results with `peg-hs parse --interpret --ignore-predicates` and with `packages/peg-clib/test/expected/`. `examples/peghs-c/test.sh` links the example with both libraries, and runs it from a copy of `lib/shared/`. On Linux, after fetching the data of TOML, Lua and CommonMark, `peghs_parse` returns 0 or 1 for every valid input of the conformance tests of TOML and CommonMark, and 0 for every input of Lua, whose grammar must load without warnings (`scripts/conformance-peghs.sh`) ([ADR 0113](docs/adr/0113-c-library-of-the-grammar-interpreter.md), [ADR 0114](docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md)). It also checks that `codes.c` refuses a grammar with a predicate that the interpreter ignores, runs the tests of `scripts/conformance-languages.sh`, and checks the inputs of `conformance/lua/cases/`. After a change of the interpreter that changes its results, `UPDATE=1 PEG_HS=peg-hs scripts/test-peghs.sh LIBPEGHS shared`, with the directory `LIBPEGHS` of `scripts/build-peghs.sh`, rewrites the expected files. `GHC` names the ghc that built the library, whose headers of the runtime `packages/peg-clib/test/rts.c` includes (default: `ghc`; [ADR 0135](docs/adr/0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md))
- **conformance-rust, conformance-scala3, conformance-fsharp, conformance-koka, conformance-idris2, conformance-ocaml**: the matrix job `conformance-languages`, which runs when the change needs the conformance tests of the languages. Each builds libpeghs and `peg-hs`, fetches the test files of `conformance/<language>/SOURCE` with `scripts/fetch-conformance.sh` (cached by `SOURCE`), and runs `scripts/conformance-languages.sh --snapshot`. The output goes to the job summary and to the artifact `conformance-<language>`, from which a record of `docs/conformance/<language>/` is made. The job fails when the grammar does not load or has a warning, when an input of `cases/` does not give its expected code or CST shape, when the fetch fails, when an input gives a code other than 0, 1 and 2, or when `codes.c` and `peg-hs parse --interpret` disagree on the first 20 inputs; inputs that differ from `manifest.tsv` do not fail it ([ADR 0114](docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md))
- **editors**: runs the tests of the editor grammars, and checks that the committed tree-sitter parser is up to date ([ADR 0034](docs/adr/0034-syntax-highlighting.md))
- **wasm**: builds the wasm reactor with `scripts/build-wasm.sh` in the pinned `nix shell` of ghc-wasm-meta, builds the native `peg-hs`, and runs the Deno tests of `wasm/test` ([ADR 0078](docs/adr/0078-grammar-analysis-in-wasm.md), [ADR 0079](docs/adr/0079-stub-wasi-imports-outside-the-contract.md))
- **lsp-latency**: runs on pull requests. When the change affects the measurement (`shouldMeasure` of `scripts/lsp-monitor-changes.mjs`), it fetches the data of Lua and CommonMark for the head and, when the base has their `SOURCE`, for the base, and measures the base and the head on the same runner with `scripts/lsp-measure.sh`, and fails when one of the twelve medians of the edit latency of the head is above 16 ms, or when the twelve cases are not all measured. The values of the base are in the job summary for comparison only. When the change does not affect the measurement, it passes without measuring. Building and measuring both revisions is expected to take more than ten minutes ([ADR 0102](docs/adr/0102-judge-performance-budgets-in-ci.md))
- **proofs**: runs `proofs.yml` on pull requests that need the check of the proofs (`needsProofs` of `scripts/ci-changes.mjs`): a change of a path under `verification/` that is not a document, or of `proofs.yml`. Other pull requests and pushes to main skip it. The check takes one and a half to two hours ([ADR 0109](docs/adr/0109-run-the-lean-proofs-nightly.md))

In a test job (`test-*`), the suites run one at a time.
This gives each suite all the cores of the runner ([ADR 0041](docs/adr/0041-split-test-jobs-and-cores.md)).
A new test suite goes to the job that keeps the jobs about the same length, from the latest CI timings in `docs/benchmarks/`.

The **adr** job of `.github/workflows/adr.yml` runs on every change, documents included, and checks the ADRs, the benchmark records and duplicate ADR numbers with adr-guard ([ADR 0076](docs/adr/0076-adr-guard-v0.10.0.md)).
After adr-guard, it runs the tests of `scripts/check-specification-translation.sh` and the script itself, which checks that the two versions of the specification have the same ADR links and the same heading levels outside fences, and that the change from the merge base (or, on a push to main, from the previous commit) does not change only one of them ([ADR 0106](docs/adr/0106-english-specification-with-a-japanese-translation.md)).

`.github/workflows/lsp-latency.yml` runs on pushes to main that affect the measurement (`shouldMeasure`), fetches the data of Lua and CommonMark, and measures the edit latency of the language server with `scripts/lsp-measure.sh`.
It gathers the cases whose median is above 16 ms into one issue.
It does not block merging ([ADR 0099](docs/adr/0099-open-an-issue-for-lsp-median-latency.md)).

`.github/workflows/nightly-proofs.yml` checks the Lean proofs on the tip of main with `proofs.yml` every night at 18:00 UTC (3:00 in Japan).
It can also be run by hand.
A change of Haskell sources or grammars can break the proofs without changing `verification/`, so this run finds what the pull requests did not check.
When a scheduled run fails, it opens an issue titled `Nightly Lean proofs fail on main`, or comments on the one that is open.
The next scheduled run that passes closes the issue.
It does not block merging, and a run by hand writes no issue ([ADR 0109](docs/adr/0109-run-the-lean-proofs-nightly.md)).

`.github/workflows/nightly-fuzz.yml` fetches the data of JSON, TOML and Lua, and runs the test suite `fuzz` on the tip of main with 100,000 cases of each property from a new seed every night at 19:00 UTC (4:00 in Japan), an hour after the check of the proofs.
It can also be run by hand.
When it fails, the summary of the job has the shrunk cases and the options `--quickcheck-replay=...` that replay them, and the log is kept as the artifact `fuzz-log`.
When a scheduled run fails, it opens an issue titled `Nightly fuzzing fails on main`, or comments on the one that is open, and the next scheduled run that passes closes it.
It does not block merging, and a run by hand writes no issue ([ADR 0121](docs/adr/0121-fuzzing-of-grammar-loading-and-the-interpreter.md)).

The six workflows `.github/workflows/golden-<language>.yml` (`rust`, `scala3`, `fsharp`, `koka`, `idris2`, `ocaml`) make `conformance/<language>/manifest.tsv` with the reference implementation of the language. They run only on a push to the branch `golden/<language>` or by hand, never on a pull request. Each installs the reference implementation, fetches the tests of `SOURCE`, runs `conformance/<language>/golden/make-manifest.sh` twice and compares the two manifests with `cmp`, and uploads the manifest as an artifact. To change the expectations, push the branch (for example `git push -f origin HEAD:golden/koka`), download the artifact with `gh run download`, commit `manifest.tsv`, and write the number of the run in `conformance/<language>/README.md` ([ADR 0114](docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md)).

`.github/workflows/release.yml` runs on a push of a tag starting with `v`, and makes a Release.
What it does is in "Release procedure".

## Benchmarks and performance

peg-hs sets no absolute performance targets besides the budgets in [`docs/budgets.md`](docs/budgets.md) ([ADR 0007](docs/adr/0007-performance-discipline.md), [ADR 0103](docs/adr/0103-performance-budgets-as-an-exception-to-adr-0007.md)).
Measurements depend on the machine.
Regressions are found by measuring before and after a change on the same machine, and comparing.
The only performance that CI checks in wall-clock time is the budgets.
They are now the two budgets of the edit latency of the language server ([ADR 0102](docs/adr/0102-judge-performance-budgets-in-ci.md)).
Their 16 ms approximates one frame at 60 FPS ([ADR 0103](docs/adr/0103-performance-budgets-as-an-exception-to-adr-0007.md)).
Measurements on GitHub Actions `ubuntu-latest` runners decide whether a budget is met. You may measure on your machine as a guide during development, but the value is for reference only: a budget is not met until the measurement in CI meets it.
On your machine, `scripts/lsp-budget.sh diagnostics` or `scripts/lsp-budget.sh semantic-tokens` prints the largest median of the six cases of that operation in ms (`CABAL=cabal-3.16.1.0` selects the cabal).
An ADR that sets a new budget decides in the same ADR how CI measures it and on which events, and writes the budget both in its acceptance conditions and in `docs/budgets.md`.

For changes touching peg-runtime or peg-codegen, run the following benchmarks before and after the change and compare them.
The benchmarks read the data of Lua and CommonMark, which the first line fetches.

```sh
for lang in lua commonmark; do scripts/fetch-conformance.sh "$lang"; done
cabal bench peg-conformance
```

Before turning memoisation off for a rule with `%nomemo`, check where memo entries accumulate, and compare peak memory in separate processes ([ADR 0017](docs/adr/0017-nomemo-implementation.md)).

```sh
cd conformance && $(cabal list-bin peg-conformance:bench:peg-bench) --memo-report
```

Measurements behind performance decisions, and measurements of CI timings, go to `docs/benchmarks/` as dated snapshots.
They do not change after that (see "Records that do not change").

## Tests of the editor grammars

`editors/` holds a TextMate grammar, a tree-sitter grammar and a VS Code extension ([ADR 0034](docs/adr/0034-syntax-highlighting.md)).
Their tests run with Node and the tree-sitter CLI (installed by `npm ci`).

```sh
cd editors && npm ci && npm test
```

The tests check that the editor grammars find the same ranges (comments, literals, character classes, actions, rule names and labels) as the notation's own grammar.
The ranges they compare with are a golden file, `editors/test/ranges.txt`, which the tests of peg-grammar write.
After changing the notation, fix the grammars in `editors/`, rewrite `ranges.txt` with the following, and then run the tests of the editor grammars.

```sh
cabal test peg-grammar --test-options=--accept
```

The scopes of each token of the TextMate grammar are compared with `editors/test/textmate.golden.txt`.
When a change of scopes is intended, rewrite it with `UPDATE=1 npm test`.

After changing the tree-sitter grammar, also commit `editors/tree-sitter-hpeg/src`, which `npm test` regenerates.
The `editors` job of CI checks that regenerating it leaves no difference from the committed files.

## Release procedure

The scope and the procedure of releases are decided in [ADR 0044](docs/adr/0044-release-v0-1-0.md).

### Versions and tags

- The published packages are peg-runtime, peg-grammar, peg-codegen, peg-lsp, peg-cli and peg-hooks, and all six are released with the same version ([ADR 0085](docs/adr/0085-generate-modules-in-the-build-with-setup-hooks.md))
- A tag is `v` followed by the first three components of the cabal version (`v0.1.0`). The fourth component of the cabal version is for re-releases without a tag
- A pre-release tag has a mark after `-`, as in `v0.1.0-rc1`. Its cabal version is the three components before `-` (`0.1.0.0`), because PVP versions cannot express rc
- Tags starting with `v` are releases, and tags containing `-` are pre-releases

### 1. Raise the versions

Change the `version` of the six `.cabal` files and the ranges of the dependencies between the packages (`peg-runtime >=0.1 && <0.2` and so on) in one commit.
Then check that the versions agree:

```sh
python3 scripts/versions.py check
```

If compatibility of `Peg.Runtime.Internal` has broken, also raise `runtimeVersions` and regenerate the generated files (see "Compatibility of peg-runtime and the PVP").

### 2. Write the CHANGELOGs

Add a heading of the version (in the form `## 0.1.0.0`) to the `CHANGELOG.md` of each package.
Under it, group the changes under Added, Changed, Removed and Fixed, in English.
Give each change an absolute link to the ADR that decided it (`https://github.com/tett23/peg-hs/blob/main/docs/adr/...`).
Pre-releases do not get headings.
The changes of `v0.1.0-rc1` go under `## 0.1.0.0`, and fixes during the rc are added under the same heading.

### 3. Tag

Merge the version change and the CHANGELOGs to main, and check that CI on main passes.
The release workflow checks the Lean proofs before it makes the Release, and a failure there means fixing and tagging again.
Tagging a commit whose nightly check of the proofs passed avoids this rework (`gh run list --workflow nightly-proofs.yml`).
Check locally that the version of the tag matches the versions of the `.cabal` files, then tag the commit of main and push the tag.

```sh
python3 scripts/versions.py tag v0.1.0-rc1
git tag v0.1.0-rc1
git push origin v0.1.0-rc1
```

### 4. Check the release workflow

Pushing the tag runs `.github/workflows/release.yml`, which does the following.

- Checks that the version of the tag matches the versions of the six `.cabal` files. If not, it fails and makes no Release
- Makes the sdists and the Haddock tarballs of the six packages, in the form that Hackage takes. The Haddock of peg-cli, which has executables only, is made with `--haddock-executables` ([ADR 0048](docs/adr/0048-release-commands-and-haddock-of-peg-cli.md))
- Builds the `peg-hs` executable for Linux (x86-64) and macOS (arm64)
- Builds libpeghs for Linux (x86-64) and macOS (arm64) with `scripts/build-peghs.sh`, tests the dynamic library, and packs `libpeghs-<version>-<platform>.tar.gz` ([ADR 0113](docs/adr/0113-c-library-of-the-grammar-interpreter.md))
- Builds the wasm reactor `peg-hs.wasm` with `scripts/build-wasm.sh` ([ADR 0078](docs/adr/0078-grammar-analysis-in-wasm.md))
- Checks the Lean proofs on the commit of the tag with `proofs.yml`. If they do not pass, it makes no Release ([ADR 0109](docs/adr/0109-run-the-lean-proofs-nightly.md))
- Creates a GitHub Release with the tarballs, the executables, the libpeghs archives, `peg-hs.wasm` and `SHA256SUMS` attached, and publishes it. A tag containing `-` is published as a pre-release
- Puts GitHub's generated release notes (the pull requests merged since the previous tag) in the body as a placeholder

Running the workflow again for the same tag replaces the files of the existing Release.
Follow the run and check the attachments with:

```sh
gh run list --workflow release.yml
gh run watch
gh release view v0.1.0-rc1
```

### 5. Write the release notes

The release notes are written with Claude Code locally, after the Release exists.
They are not written in CI, so that no API credentials are stored in CI.
Give Claude Code the following instructions, with `TAG` (this tag) and `PREV` (the previous tag) replaced.
For a pre-release, `PREV` is the tag just before it (rc tags included); for a final version, it is the previous final version.

```
Write the release notes of peg-hs TAG and save them to release-notes.md
(outside the repository, or delete it afterwards; do not commit it).

Sources:
- the commits in `git log PREV..TAG`
- the pull requests merged in that range (`git log --merges PREV..TAG`,
  `gh pr list --state merged --base main`)
- the ADRs adopted in that range: `git diff --name-status PREV..TAG -- docs/adr/`,
  and the status lines that changed to 採択
- the CHANGELOG.md of each of the six packages (packages/*/CHANGELOG.md)

Format:
- English.
- Sections "Added", "Changed", "Removed" and "Fixed"; add other sections
  (for example "Documentation" or "CI") only when needed, and omit empty ones.
- Each item: one sentence on what changed for a user, then a link to its
  commit or pull request, and an absolute link to its ADR,
  https://github.com/tett23/peg-hs/blob/main/docs/adr/NNNN-name.md.
  Check that every ADR link points to an existing file.
- A section "Known limitations" with one line that links to
  https://github.com/tett23/peg-hs/blob/main/README.md#known-limitations
- A section "Assets" that names the attached files: the sdists and Haddock
  tarballs of the packages, the peg-hs executables for x86_64-linux and
  aarch64-macos, the libpeghs archives for the same platforms, peg-hs.wasm,
  and SHA256SUMS.

If there is no previous tag (the first release), do not list changes; write
the features of each package, each with absolute links to the ADRs that
decided it, following the CHANGELOGs.
```

A person reads the notes, fixes any mistakes, and then replaces the body of the Release:

```sh
gh release edit v0.1.0-rc1 --notes-file release-notes.md
```

The person checks the grouping of the changes, the commit or pull request link of each item, that the absolute ADR links open, and the link to the known limitations.

### 6. Upload to Hackage

The workflow does not upload to Hackage, so that no Hackage credentials are stored in CI.
Download the attachments of the Release, check the checksums, and upload by hand with `cabal upload`.

```sh
gh release download v0.1.0-rc1 --dir release
cd release
shasum -a 256 -c SHA256SUMS
```

Without `--publish`, `cabal upload` uploads a candidate.
A candidate is for checking how the package looks on Hackage, and is kept apart from published versions.
Upload the packages in the order of their dependencies (peg-runtime, peg-grammar, peg-codegen, peg-lsp, peg-cli, peg-hooks).

```sh
cabal upload peg-runtime-0.1.0.0.tar.gz peg-grammar-0.1.0.0.tar.gz peg-codegen-0.1.0.0.tar.gz peg-lsp-0.1.0.0.tar.gz peg-cli-0.1.0.0.tar.gz peg-hooks-0.1.0.0.tar.gz
cabal upload --documentation peg-runtime-0.1.0.0-docs.tar.gz peg-grammar-0.1.0.0-docs.tar.gz peg-codegen-0.1.0.0-docs.tar.gz peg-lsp-0.1.0.0-docs.tar.gz peg-cli-0.1.0.0-docs.tar.gz peg-hooks-0.1.0.0-docs.tar.gz
```

On the candidate pages, check the documentation of the modules, the description and examples at the top of each module, the CHANGELOG and the dependencies.

- **Pre-releases (`v0.1.0-rc2` and so on)**: upload nothing to Hackage, not even candidates. Release candidates are distributed through GitHub Releases, and checking how the packages look on Hackage once, before the final version, is enough ([ADR 0058](docs/adr/0058-no-hackage-candidates-for-pre-releases.md))
- **Final versions (`v0.1.0` and so on)**: after uploading and checking the candidates, upload the same files with `--publish` to publish them

```sh
cabal upload --publish peg-runtime-0.1.0.0.tar.gz peg-grammar-0.1.0.0.tar.gz peg-codegen-0.1.0.0.tar.gz peg-lsp-0.1.0.0.tar.gz peg-cli-0.1.0.0.tar.gz peg-hooks-0.1.0.0.tar.gz
cabal upload --publish --documentation peg-runtime-0.1.0.0-docs.tar.gz peg-grammar-0.1.0.0-docs.tar.gz peg-codegen-0.1.0.0-docs.tar.gz peg-lsp-0.1.0.0-docs.tar.gz peg-cli-0.1.0.0-docs.tar.gz peg-hooks-0.1.0.0-docs.tar.gz
```

After publishing a final version, update the status at the top of the README and of this document to say that peg-hs is on Hackage.

### Hand checks of the language server

The language server is checked by hand in VS Code, Neovim and Helix: diagnostics, formatting, go to definition, hover, document symbols and semantic tokens.
The owner of the repository does this when convenient.
It is not a condition of a release, rc or otherwise.
The results (the editor and its version, the features checked, the problems) go to `docs/editors/` as records, which do not change after they are committed.
The commit that adds a record removes the "unverified" note from the README's configuration example for that editor.

## License

peg-hs is licensed under the MIT License.
Contributions are published under the MIT License.
