# peg-hs Specification

This is the English version of the specification, and it is the authoritative version.
The Japanese translation is [docs/specifications.ja.md](specifications.ja.md).
When the two versions disagree, the English version is correct, and the Japanese version is fixed to match it ([ADR 0106](adr/0106-english-specification-with-a-japanese-translation.md)).

peg-hs is a toolchain that generates Haskell parsers from PEG (Parsing Expression Grammar) definitions.
It accepts the whole syntax of standard PEG and left recursion, and it generates Haskell source code from grammar definition files.
Its first user is the typesetting system Golem, but peg-hs itself is developed as a general-purpose library that does not depend on Golem.

This document defines what peg-hs can do, how it is distributed, what it deliberately does not adopt, its design principles, its module structure, and its order of development.
It does not describe the details of the implementation; it links to the ADRs (Architecture Decision Records, the records of design decisions) that decided them.
The ADRs are numbered in sequence in `docs/adr/`.
A committed ADR is not changed, except for changes to its status line and changes to its links only.
The records of the measurements on which decisions about performance are based are in `docs/benchmarks/`, and they are not changed after they are committed either.
[adr-guard](https://github.com/tett23/adr-guard) v0.14.0 checks these two rules in a pre-commit hook and in CI ([ADR 0043](adr/0043-adr-guard-v0.8.0.md), [ADR 0047](adr/0047-adr-guard-v0.8.1.md), [ADR 0059](adr/0059-adr-guard-v0.8.2.md), [ADR 0060](adr/0060-adr-guard-v0.8.3.md), [ADR 0076](adr/0076-adr-guard-v0.10.0.md), [ADR 0127](adr/0127-update-adr-guard-to-v0.14.0.md)).
The `adr` job also runs `scripts/check-specification-translation.sh`, which checks that the two versions of the specification have the same links to ADRs and the same structure of headings, and that a change does not change only one of the two versions ([ADR 0106](adr/0106-english-specification-with-a-japanese-translation.md)).
A pull request is merged automatically when the checks that main requires (`adr` and `ci`) pass.
`ci` is the job that gathers the results of the CI jobs ([ADR 0072](adr/0072-required-checks-for-auto-merge.md)).
On both pull requests and pushes to main, CI decides with `scripts/ci-changes.mjs` whether a change needs the build and the tests.
When a change has only documents (files under `docs/` and `.md` files) that neither the build nor the tests read, the build and test jobs are skipped and `ci` succeeds.
The documents that the build or the tests read are kept as a list of inputs in `scripts/ci-changes.mjs`; they are now `docs/syntax.md`, `docs/syntax.en.md`, `README.md`, `README.ja.md`, `editors/README.md`, `conformance/commonmark/tabs/*.md`, `docs/audits/2026-11-07-inj-module.hpeg.txt`, `packages/*/CHANGELOG.md`, and `docs/budgets.md`.
When these change, the build and the tests run ([ADR 0101](adr/0101-run-ci-for-documents-that-tests-read.md), [ADR 0102](adr/0102-judge-performance-budgets-in-ci.md)).
Absolute performance targets and performance gates in CI are placed only as the budgets in [`docs/budgets.md`](budgets.md) ([ADR 0007](adr/0007-performance-discipline.md), [ADR 0103](adr/0103-performance-budgets-as-an-exception-to-adr-0007.md)).
Whether a performance budget is met is decided by measurements on the `ubuntu-latest` runners of GitHub Actions.
Local measurements are for reference and are not used to decide whether a budget is met.
A budget is written both in the acceptance criteria of the ADR that sets it and in [`docs/budgets.md`](budgets.md).
An ADR that sets a budget decides, in the same ADR, how CI measures the budget and on which events ([ADR 0102](adr/0102-judge-performance-budgets-in-ci.md)).
The edit response time of the language server is measured in 12 cases: with the Memo and Golem grammars, an edit at the beginning, in the middle, and at the end, each measured up to the diagnostics and up to the response to semantic tokens.
The value of each case is the median of the time per run of each sample ([ADR 0099](adr/0099-open-an-issue-for-lsp-median-latency.md)).
The procedure of the measurement is in `scripts/lsp-measure.sh`, which the check of pull requests, the measurement on main, and the budget command `scripts/lsp-budget.sh` share ([ADR 0102](adr/0102-judge-performance-budgets-in-ci.md)).
In a pull request with a change that affects the measurement, the `lsp-latency` job of CI measures the base and the head on the same runner.
Both the base and the head use the Memo grammar of the base.
When the median of any of the 12 cases of the head exceeds 16 ms, or when the 12 cases are not all measured, the job fails, and the required check `ci` fails too.
The values of the base are written to the job summary only for comparison, and the result of the job does not change when the base cannot be measured.
A change that does not affect the measurement succeeds without measuring ([ADR 0102](adr/0102-judge-performance-budgets-in-ci.md)).
A change that affects the measurement is also measured when it enters main, and the cases whose median exceeds 16 ms are gathered into one issue.
Even a single excess is recorded, including one caused by variation in the environment ([ADR 0099](adr/0099-open-an-issue-for-lsp-median-latency.md)).
The total number of skipped tests across the Haskell and Node.js test suites is also kept in [`docs/budgets.md`](budgets.md) with a budget of 0, measured by `scripts/test-skip-budget.sh` ([ADR 0151](adr/0151-enforce-zero-test-skips-budget.md)).
On pull requests and pushes, the `test`, `peghs`, and `editors` jobs fail if any test is skipped, and on pushes to main, `budget-measure` and `budget-report` measure the budgets in [`docs/budgets.md`](budgets.md) and record violations as issues.

## Purpose

PEG is a form that writes a grammar as a procedure of "how to read the input".
It tries the alternatives in the order in which they are written and takes the first one that succeeds (ordered choice), so a grammar is never ambiguous, and small grammars can be combined into large ones.
However, a rule that begins with a call of itself (**left recursion**) falls into infinite recursion in a naive implementation.
Left-associative operators and left-associative postfix constructs (method calls, subscripts, field references) are naturally written with left recursion, and this restriction has forced grammar writers to rewrite them unnaturally and to reassociate the results.
peg-hs supports left recursion at the level of the semantics, so that grammars can be written in their natural form.

The parser is not assembled from combinators at run time; it is generated as source code from a grammar definition file.
The generated code can be committed to a repository, where it is reviewed and versioned.
A generated parser depends only on the runtime library peg-runtime, so the user's project does not depend on the generator of peg-hs itself.

The packages are published on Hackage under the MIT license ([ADR 0009](adr/0009-hackage-publication.md)).
The form of publication and the versioning are defined in the section "Distribution and versions".

## Capabilities

### Accepted grammars

peg-hs accepts the whole syntax of standard PEG as defined by Ford.

- Sequence, ordered choice `/`
- Repetition `*` `+`, option `?`
- Lookahead predicates `&` `!`
- Any character `.`, literals, character classes
- Rules with direct and indirect left recursion

The semantics of left recursion follows the bounded left recursion of Medeiros et al. ([ADR 0001](adr/0001-bounded-left-recursion.md)).
In this semantics, a left-recursive rule starts from "the result of expanding it only once" and grows the result by increasing the number of expansions until it can no longer read further.
Direct left recursion such as `E <- E '+' n / n` produces a left-associative syntax tree, and indirect left recursion across several rules is handled by the same semantics.
Left recursion preceded by a nullable expression (an expression that may accept the empty string), hidden left recursion, is intended to work under the same semantics, and tests confirm it.
However deeply left-recursive rules are nested, the number of evaluations stays within a bound proportional to the number of levels and the length of the input ([ADR 0024](adr/0024-discard-seed-dependents-only.md)).
In the recovering mode, `e ^l` with `%recover l R` tries `R` at the position where `e` failed, so it behaves like `e / R`.
The decision of which rules take part in left recursion counts this call of `R` as a leftmost call too, and a rule that comes back to the same position through a recovery rule is a left-recursive rule too ([ADR 0095](adr/0095-left-recursion-through-recovery-rules.md)).
Therefore, a parse in the recovering mode terminates even when it comes back to the same position.
The restrictions on parameterized rules and on `%nomemo` rules also apply to the rules counted in this way.

Expressions of a grammar nest at most 256 levels deep.
Each group's parentheses, each prefix and postfix operator (`&`, `!`, `$`, `*`, `+`, `?`), each label (`^`), and each argument of a template call counts as one level.
A grammar that exceeds the limit is an error `the expression nests deeper than 256` at the position of the level that exceeds it.
The parser of the notation stops before it enters a level beyond the limit, so the time to reject a deep nesting stays within a bound proportional to the length of the input.
`gen`, `fmt`, `lint`, `parse`, the language server, and wasm all reject grammars at this limit.
The limit cannot be changed ([ADR 0080](adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)).

As extensions outside standard PEG, peg-hs accepts the following four ([ADR 0012](adr/0012-context-sensitive-extensions.md)).
They are for writing languages, such as CommonMark, whose reading depends on context such as the width of the indentation or the number of open brackets.
All of them keep the invariant "the result of a rule is a function only of the combination of the rule, the arguments, and the position, and of the parse environment".
Because of this invariant, the mechanism that remembers and reuses the result of evaluating the same rule at the same position (**memoization**) and the mechanism that grows the results of left recursion keep their premises.

- **Semantic predicates** `&{ expression }` `!{ expression }`: pure Boolean expressions that refer to bindings on their left and so on
- **Parameterized rules** `Name(expression)`: rules that take value arguments. Different arguments are remembered as different results. They must not take part in left recursion
- **Parse environment** `%env type`: passes, through the entry point, a value that does not change during the whole parse; `_env` refers to it
- **Column reference** `_col`: the column of the position of evaluation. `%tabstop N` specifies the width of a tab. It also handles reading only part of a tab as indentation ([ADR 0018](adr/0018-tab-partial-consumption.md))

Memoization also applies to repetitions.
When a repetition is memoized, the rest of its `*` or `+` match from a position (its suffix) is evaluated at most once at each position, and in a parameterized rule at most once for each combination of arguments, as often as if the repetition were written as a right-recursive rule ([ADR 0122](adr/0122-memoise-repetitions.md)).
Each call evaluates a repetition as a loop when the rule has `%nomemo`, when a predicate or argument in the repetition refers to an enclosing binding, or when `%nomemo-repeat` selects the repetition ([ADR 0129](adr/0129-selectively-disable-repetition-memoisation.md)).
Such loops can take time quadratic in the length of the input.

For convenience, the notation has the following three.

- **Unit values**: an alternative without an action returns the value of its element when exactly one element has a value. An unbound `()` value is not counted then ([ADR 0030](adr/0030-unit-values-are-not-counted.md))
- **Unused values**: an expression in a position whose value is not used, such as inside a text capture `$e`, inside a lookahead, or an unbound element of an alternative with an action, is not an error even when the types of its values differ between alternatives ([ADR 0026](adr/0026-discard-unused-values.md))
- **Rule templates** `Name<expression, ...>`: rules that take rules or expressions as arguments. They are expanded into ordinary rules at generation time for each combination of arguments, so memoization and the semantics of left recursion apply to the expanded rules as they are ([ADR 0031](adr/0031-rule-templates.md)). The arguments of a template can use the arguments of the caller, and a template can also have value arguments (`Name<p>(n :: Int)`). The expanded rule becomes a parameterized rule with them as its arguments ([ADR 0055](adr/0055-templates-and-parameterized-rules-in-stages.md))

Rule names and binding names can use Unicode letters and digits ([ADR 0020](adr/0020-unicode-identifiers-self-hosted.md)).

### Generated code

The generator reads a grammar definition file (`.hpeg`) and writes a single Haskell module.

- Each rule has a result type that the user specifies, and the parser returns values of the user-defined syntax tree type (AST) directly, without an intermediate representation ([ADR 0003](adr/0003-typed-semantic-actions.md))
- The generated code is thin code that runs on peg-runtime, and peg-runtime carries the mechanisms of memoization and left recursion
- The generated module exports the entry point of the start rule, `parse :: Text -> Either ParseError a`. An entry point requires that the whole input is consumed. `%entry` creates entry points for other rules as well. The range of the exports, the mechanism that keeps the generator's internal names from colliding with the user's names, and the way positions are counted are defined in [ADR 0014](adr/0014-generated-module-api.md)
- An entry point takes only `Text`. UTF-8 bytes read from a file or elsewhere are converted to `Text` with peg-runtime's `decodeInput :: ByteString -> Either Utf8Error Text` before they are passed to an entry point. `decodeInput` removes a leading BOM, and for input that is not valid UTF-8 it returns the position of the start of the first invalid sequence as a `Utf8Error`. This position is counted in bytes after the BOM is removed, in the same way as the positions of `ParseError`. `renderUtf8Error` turns it into a line `line:column: invalid UTF-8` ([ADR 0093](adr/0093-utf8-bytestring-input.md))
- When a Haskell expression written in an action causes a type error, GHC reports it at the line and column of the `.hpeg` file ([ADR 0014](adr/0014-generated-module-api.md))
- Haskell embedded in a grammar (verbatim blocks, actions, semantic predicates, `%env`) runs with the user's privileges when the generated module is compiled and used. This is the trust boundary. Values outside the embedded blocks (the value of `%module`, the items of `%export`, the names of the grammar file and the output file) also enter the generated module. peg-hs checks them and rejects values that can be read as Haskell declarations. The value of `%module` must be a Haskell module name separated by dots. An item of `%export` must have one of the lexical forms of an item of an export list (a name, which may be qualified; a type name followed by `(..)` or by a parenthesized list of names and parenthesized operators; a parenthesized operator; any of these preceded by `type` or `pattern`; `module` and a module name). A qualified `do` and reserved symbols such as `(->)` are rejected. A qualified `mdo` is rejected when `RecursiveDo` or `DoRec` is enabled, and arrow operators such as `(-<)` are rejected when `Arrows` is enabled. The decision applies the grammar's `%language` in the order in which they are written. Extension options passed to GHC after generation may change how the same item is interpreted. Both errors are reported at the position of the value. When the name of a file contains a control character (U+0000 to U+001F and U+007F), it is an error `the file name contains a control character` at line 1, column 1, and nothing is generated ([ADR 0080](adr/0080-fixes-of-the-security-audit-of-2026-11-07.md))
- `%language` enables language extensions in the generated module. `RebindableSyntax`, which changes the meaning of the generated code, is rejected ([ADR 0016](adr/0016-language-extensions.md))
- `%nomemo` turns off memoization for each rule. It cannot be given to rules that take part in left recursion ([ADR 0006](adr/0006-memoization-control.md), [ADR 0017](adr/0017-nomemo-implementation.md))
- The lexical rule of module names of `%module` also applies to the destination given by `--strip-labels MODULE`. An invalid name is rejected, and nothing is generated ([ADR 0097](adr/0097-verify-hpeg-and-generated-haskell-in-lean.md)).
- When the name of an argument of a rule or a binding name of a sequence is a Haskell reserved word, a diagnostic is returned when the declarations are assembled, and nothing is generated. `mdo` and `rec` are treated as reserved words when `RecursiveDo` is enabled, and `proc` and `rec` when `Arrows` is enabled; when they are disabled, these are treated as ordinary names. An argument name `_` is accepted as a wildcard, and the corresponding value and type of the memoization key become `()`. A binding name `_` of a sequence is rejected by the existing check of rules as a name reserved for the generator ([ADR 0097](adr/0097-verify-hpeg-and-generated-haskell-in-lean.md)).
- `peg-hs gen --export NAME` selects which of the names of the entry points and of `%syntax` to export. The names of `%export` are always exported. Declarations referred to only from names that are not selected (rules, fields of the memo table, constants of syntax kinds, and so on) are not written. A name that the generator does not define is an error ([ADR 0061](adr/0061-select-generated-exports.md))
- A generated module whose declarations `--export` pruned does not warn about unused imports and unused top-level bindings. Parts of the verbatim blocks used only by the actions of pruned rules become unused, and the generator does not parse Haskell, so it cannot know which parts they are ([ADR 0062](adr/0062-warnings-of-pruned-generated-modules.md))
- In a `%syntax` grammar, the value of an alternative without an action in a rule without a type annotation is `()` whatever the values of its elements are. The elements are generated with their values discarded, and bound elements are still bound for semantic predicates and arguments. Grammars without `%syntax` and rules with a type annotation (including `:: ()`) are not subject to this rule ([ADR 0068](adr/0068-untyped-rules-in-syntax-grammars.md))
- In a grammar without `%syntax`, a rule without a type annotation whose alternatives have no actions gets its type from the values of the alternatives. The type is `()` when no alternative has a value other than `()`; it is that type (inferred) when every alternative has exactly one value other than `()` and the types are all the same; otherwise it is an algebraic data type generated for the rule. Because rules call each other, the type is decided in two stages: a fixed point of whether it is `()`, and a fixed point of the inferred types. Types are compared as strings without white space, and aliases are regarded as different types. When types cannot be compared, the decision falls on the side of generating a type, so the classification never makes the types of the generated module disagree. The name of the generated type is the rule name with its first letter in upper case (`Rule'` is added to a rule name without upper case letters), it has a constructor for each alternative, and the arguments of a constructor are the values other than `()` of the alternative in the order in which they appear. The default name of a constructor is the name of the type when there is one alternative, and the name of the type followed by the number of the alternative when there are two or more, and `@name` at the end of an alternative changes it. A type with one constructor with one argument is a `newtype`. Generated types derive `Eq` and `Show` by default, and `%deriving` changes the classes to derive. Generated types are exported with their constructors, and when `--export` narrows the entry points, only the types reachable from the types of the exported entry points are exported. This rule does not change the generated code of grammars that could already be generated ([ADR 0075](adr/0075-generated-types-for-rules-without-actions.md))

The comment at the top of a generated module writes the range of versions of peg-runtime that the module needs, in the form `peg-runtime >=0.1 && <0.2` ([ADR 0046](adr/0046-docs-cli-and-ci-before-v0-1-0.md)).
The generated code uses the internal module of peg-runtime that exists only for the generated code (`Peg.Runtime.Internal`).
A change of this module may make old generated code stop working with a new peg-runtime.
Therefore, the range is raised only when compatibility breaks, and a change of this module is treated as a major change under the PVP.

The generator produces byte-for-byte identical output from the same grammar and the same arguments.
However, the generated module records the paths of the grammar and the output passed to `peg-hs gen` as they were passed.
This is so that the positions of GHC's errors point at lines of the `.hpeg`.
Therefore, passing absolute paths makes the output differ from machine to machine.
Passing paths relative to the directory of the package that compiles the generated module gives the same output on every machine, and editors can open the positions of errors ([ADR 0046](adr/0046-docs-cli-and-ci-before-v0-1-0.md)).

### Importing rules from other files

A grammar can import rules from other files ([ADR 0092](adr/0092-import-rules-from-other-grammars.md)).
A file whose rules are imported is called a **library**.
A library is a `.hpeg` file that has `%library` without arguments, and it has only `%library`, comments, and rules (type annotations, definitions, templates, parameterized rules).
Other directives, verbatim blocks, and `%import` are errors at their positions.
A grammar that has `%module` (a root grammar) can write `%import path`, one on each line, any number of times.

- **Paths**: a path is relative to the directory of the root grammar. There is no search path. A path consists of one or more parts separated by `/` and does not begin with `/`; each part is a non-empty sequence of ASCII letters, digits, `_`, `-`, and `.` and is not `.` or `..`; and the last part ends with `.hpeg`. A path that does not fit is an error at the position of the argument of `%import`. Therefore only files in the directory of the root grammar and below it can be imported, and comparing paths as written decides whether two files are the same. No part of a path may be a symbolic link; a link is not followed and is an error `cannot import P: it is a symbolic link`. A file that cannot be read is an error `cannot import P: no such file`, a file without `%library` is an error `P is not a library: it has no %library directive`, and the second occurrence of the same path is an error `P is imported twice`
- **Names**: the rules of the root grammar and the libraries form one set of names; there are neither qualified names nor imports of selected rules. When two files have rules of the same name, it is an error `duplicate definition` at the position of the definition read later. The order of reading is the root grammar, then the libraries in the order of `%import`. A rule of a library can call only rules of the same library, and other calls are errors `undefined rule`. The root grammar can call imported rules and templates in the same way as its own rules and can name them in directives. Rules of a library that are not reachable from the root grammar are neither errors nor generated
- **Checking alone**: a library can be checked by itself. That check does not do the checks that cannot be decided without the root grammar (the start rule and reachability, the values and types of rules)
- **Generation**: the output is a single module; the rules are arranged as the root grammar, then the libraries in the order of `%import`, and then put through the same checks and generation as before. Only the root grammar makes the decisions about the module (the module name, language extensions, `%env`, `%syntax`, `%deriving`, `%export`, `%safe`, `%recover`), and the Haskell names of a library are resolved in the module of the root grammar. The `{-# LINE #-}` of an action of a library points at the path that joins the directory of the path of the root grammar and the path of `%import` with `/`
- **Positions**: errors and warnings are reported in the file where they occur. A position `Loc` of peg-grammar has, in addition to the line and the column, the file that it is in: the root grammar (`0`), or the library of the nth `%import`. Positions in diagnostic messages give the file name for other files and the line and column alone for the same file ([ADR 0096](adr/0096-file-names-of-positions-in-messages.md))

Passing a library to `peg-hs gen` is an error `missing %module directive`, as before.

The self-hosted parsers use an import in each of `Peg.hpeg` and `PegSyntax.hpeg`
to share the rules in `PegRules.hpeg` ([root ADR 0125](adr/0125-write-the-syntax-tree-variant-in-hpeg.md)).
Each root defines its own `TopItem` and the identical `File` rule that calls it ([root ADR 0132](adr/0132-keep-file-and-topitem-in-the-root-grammars.md)).
The syntax-tree root also defines the error recovery rules.

### Generation in the build

Instead of generating with the command and committing, a module can also be generated from a grammar in the build of the user's cabal package ([ADR 0085](adr/0085-generate-modules-in-the-build-with-setup-hooks.md)).
`Peg.Hooks` of the package peg-hooks provides the hooks `pegSetupHooks :: [Grammar] -> SetupHooks` for `build-type: Hooks` (SetupHooks, from Cabal 3.14).
`Grammar` is a pair of the path of a grammar file (relative to the root of the package) and the name of the module to generate.
The user makes this value the `setupHooks` of their `SetupHooks.hs`.
It is combined with other hooks with `<>`.

The hooks register one pre-build rule for each grammar.
A rule has the grammar file and the files of the libraries that the grammar imports as its inputs, and the module in the autogen directory of the component as its output ([ADR 0092](adr/0092-import-rules-from-other-grammars.md)).
A rule reads the grammar, makes the same checks as `peg-hs gen`, and writes the module.
`peg-hs gen` and the rules use the same public function of peg-codegen (`generateWithWarnings`).
The `{-# LINE #-}` of the module points at the grammar by the path written in `Grammar`, and at the generated module itself by its path relative to the root of the package.
Errors are written to the standard error in the form of `renderDiagnostic`, and they stop the build.
Warnings about labels are written in the same form as `peg-hs gen`, and the build continues.
When the `%module` of the grammar differs from the module name of `Grammar`, it is an error at the position of `%module`, and the build stops.
There is nothing that corresponds to `--Werror`, `--strip-labels`, `--export`, or `--debug-entry`.
A rule is registered only for the components that list the module in `autogen-modules`.
When the version of peg-hooks changes, cabal rebuilds the setup script, and the rules generate the modules again.

The grammar files and the files of the libraries that the grammars import are listed in `extra-source-files` of the `.cabal`.
Without them, cabal does not see changes of the grammars and builds with the old modules.
The user needs `cabal-version: 3.14` or later, and a cabal-install that can use Cabal 3.14 or later as a setup dependency.
The Cabal that comes with GHC 9.10 is 3.12, so the first build builds Cabal from source.

Generated modules compile with GHC 9.10, 9.12, and 9.14 ([ADR 0045](adr/0045-fixes-before-v0-1-0.md)). CI checks only ghcup's recommended version (9.10), and 9.12 and 9.14 were checked up to v0.1.0-rc2 ([ADR 0057](adr/0057-recommended-ghc-only.md)).

### Lossless syntax tree

For a grammar with `%syntax`, in addition to the entry points of typed values, entry points are generated that return a syntax tree that loses not a single character of the original text (a **CST**, concrete syntax tree) ([ADR 0019](adr/0019-lossless-syntax-tree.md)).
Calls of rules become nodes, matches of terminals become tokens, and rules for white space and comments also stay in the tree.
Concatenating the tree gives back the original input.
From each node of the tree, its parent and its absolute position can be followed, and a typed accessor function is generated for each binding.
It is for uses that handle white space and comments, such as linters and formatters.

For traversals that only need kinds, child labels, and token text, `Peg.Runtime.Syntax.syntaxGreen :: SyntaxNode -> GreenNode` returns the green node held by a root or subtree in constant time.
`greenNodeChildren` lists its children in source order, paired with their optional binding labels.
The current node's absolute offset, parent, and label in its parent are available through its `SyntaxNode` view. [ADR 0134](adr/0134-expose-the-green-syntax-tree.md)

A grammar that uses only the syntax tree can be written with `%syntax` and without type annotations or actions.
The value of a rule without a type annotation is `()` even when it contains captures or calls of rules with type annotations, and the user takes values out of the syntax tree ([ADR 0068](adr/0068-untyped-rules-in-syntax-grammars.md)).
The cost of building the syntax tree is the same in this style too, so a grammar that needs speed is written without `%syntax`, with type annotations and actions.

### Static checks

The generator checks the grammar and reports the following problems before generating code.

- References to undefined nonterminals
- Rules unreachable from the start rule
- Repetitions of nullable expressions (the form `e*` where `e` accepts the empty string; it is rejected because it would be an infinite loop at run time)
- `%entry` that names the same rule twice ([ADR 0038](adr/0038-label-check-precision-and-strip-labels-entries.md))
- References to bindings that the code cannot see. Three cases are reported at the position of the name in the code: a semantic predicate or an argument of a rule that refers to a binding on its right (including its own binding), a reference to a binding inside parentheses (which the generated code does not bind), and a reference to a binding of another alternative. The names of the code are read at the lexical level, and names inside strings, characters, comments, qualified names, and field selections are not regarded as references. Names that are not bound in the rule are not checked ([ADR 0082](adr/0082-static-check-of-binding-references.md), [ADR 0083](adr/0083-bindings-inside-a-group-are-not-visible.md))

It also checks whether the positions of labels (see the next section, "Recovery from syntax errors") are safe, and it warns about labels that may be dangerous ([ADR 0028](adr/0028-label-safety-check.md)).
A label is safe when, on the grammar with all the other labels removed, removing the label does not change the accepted language ([ADR 0029](adr/0029-label-safety-implementation-deviations.md)).
The check decides each label on the grammar with the other labels removed, so the decision does not change with the presence of the other labels ([ADR 0087](adr/0087-other-labels-do-not-change-the-label-check.md), [ADR 0088](adr/0088-correct-the-second-example-of-adr-0087.md)).
When all labels are safe, the grammar with the labels and the grammar without them accept the same language.
The check is an approximation: a label that it decides is safe is safe, but it may warn about a safe label.
To make the approximation tighter, it compares after removing common prefixes across calls of rules, interprets constant semantic predicates such as `&{ False }`, and compares using the second and later characters as well when the leading literal is fixed ([ADR 0038](adr/0038-label-check-precision-and-strip-labels-entries.md)).
`%safe` stops the warning for a label that the author has checked.

### Error reporting

The representation of failures has the type of labeled failures.
A failure reports the position that the parse reached farthest (the farthest position) and what was expected at that position (the set of the terminals that failed, the expected set) ([ADR 0005](adr/0005-error-reporting.md)).
Position information holds both the byte offset and the line and column ([ADR 0008](adr/0008-source-positions.md)).
The author of a grammar can give a rule a **display name** (a noun phrase that refers to the rule in the display of errors) with `%expect` ([ADR 0089](adr/0089-rule-names-and-label-messages-in-errors.md)).
When the farthest failure inside a rule with a display name is at the position where the rule begins, the expected set at that position is replaced with the display name alone.
A failure after the rule has read something is not replaced.
Display names come before terminals in the expected set, and they do not change the accepted language or the farthest position.
`renderParseError` turns a failure into a sentence of the form `line:column: expected A, B or C` ([ADR 0014](adr/0014-generated-module-api.md)).
When the parse fails by a thrown label and the thrown label has a **message** of `%message`, the form is `line:column: message` in place of `line:column: expected A, B or C` ([ADR 0089](adr/0089-rule-names-and-label-messages-in-errors.md)).

### Recovery from syntax errors

The author of a grammar writes `e ^label` (a **label**) at a position where a failure is a syntax error, and gives a recovery rule for each label with `%recover` ([ADR 0021](adr/0021-error-recovery.md)).
A thrown label stops the backtracking of ordered choice.
An entry point of the recovering mode skips the input to a synchronization position with the recovery rule, continues the parse, and returns the list of syntax errors.
For a `%syntax` grammar, it returns, for any input, a syntax tree that contains the recovered ranges as error nodes.
The losslessness of the syntax tree holds for input with errors too.
An entry point of the non-recovering mode stops at the first failure and includes the thrown label and its message in the failure.
A recovered syntax error also has the message of the label.
In a position where the value of the labeled expression is not used, both the value of the recovery rule and the value of the labeled expression are discarded.
Therefore, the generated parser compiles even when the types of the two values differ ([ADR 0021](adr/0021-error-recovery.md), [ADR 0026](adr/0026-discard-unused-values.md), [ADR 0094](adr/0094-fixes-of-recovered-labels-duplicate-alternatives-and-incremental-quotes.md)).
`renderSyntaxError` turns a syntax error into a sentence of the same form as `renderParseError` ([ADR 0089](adr/0089-rule-names-and-label-messages-in-errors.md)).

### Parsing without GHC

`Peg.Grammar.Interpret` of peg-grammar has an interpreter that interprets a grammar and parses input ([ADR 0090](adr/0090-grammar-interpreter-without-ghc.md)).
The interpreter does not call GHC.
It assembles the parsers of the rules at run time from the same peg-runtime functions as the generated code, and runs them with the same running functions.
Left recursion, memoization, labels, recovery, and expected sets go through the same implementation as the generated code, so for a grammar that it can interpret, the `ParseError` on rejection and the syntax tree on acceptance are the same as those of the generated parser.
For a grammar without `%syntax`, the interpreter also builds a syntax tree, as if `%syntax` were added.
It also returns the tree and the list of `SyntaxError` of the recovering mode.
The choice of the memoization function that wraps a rule and the choice of the elements that give the children of a syntax tree the names of bindings share the functions of peg-grammar with the generator.

It does not return the values of actions.
It does not read actions and verbatim blocks, because they are Haskell code.
However, the values of the rules without type annotations and actions are decided by the grammar alone, so `interpretValueRecover` returns them as JSON together with the tree and the errors of the recovering mode ([ADR 0105](adr/0105-json-output-of-the-parse-command.md), [JSON of a parse](#json-of-a-parse)).
Semantic predicates and arguments of rules are also Haskell expressions, but it evaluates only those of the following forms.

- Predicate: `True`, `False`, or `term comparison term`. The comparison is one of `==`, `/=`, `<`, `<=`, `>`, `>=`
- Term: `atom`, `atom + atom`, `atom - atom`
- Atom: a non-negative decimal integer, the name of an argument of the rule, `_col`

The name of an argument refers to the argument only at a position where no binding of the same name is visible on its left.
The arguments that matter to the result of the parse are decided by following the arguments that predicates read and the actual arguments passed to those arguments.
The type of an argument that matters must be written as `Int`, and the actual arguments of arguments that do not matter are not evaluated.
A grammar with predicates outside these forms, or a grammar that passes actual arguments outside these forms to arguments that matter, is not accepted; all the predicates and actual arguments that cannot be interpreted are reported with their positions.
A predicate that cannot be interpreted is never regarded as success or failure.
`_env` is not an atom, so a `%env` grammar is interpreted without the value of the environment only when the predicates and the arguments that matter do not read `_env`.

`interpreterIgnoringPredicates` of `Peg.Grammar.Interpret` ignores the predicates that cannot be interpreted instead of rejecting the grammar ([ADR 0113](adr/0113-c-library-of-the-grammar-interpreter.md)).
An ignored predicate, `&{ e }` or `!{ e }`, succeeds without reading input.
The predicates to ignore are decided once for the whole grammar, as a fixed point.
The set starts with the predicates that are of the forms above when every argument not hidden by a binding on its left is an atom, and the arguments that they read are found by the same fixed point as above.
A predicate leaves the set when an argument that it reads, also through callers, does not have the type `Int`, or is passed an actual argument that cannot be interpreted in some call.
This is repeated until the set does not change, and the predicates outside it are ignored.
The predicates that read `_env` are ignored, so a `%env` grammar is not rejected for them.
Templates that are not expanded and the other errors of a grammar are errors with this setting too.
Each ignored predicate gives a warning `the predicate &{ e } is ignored` (`!{ e }` for a negative one) at its position; the warnings are merged by position and text, and sorted by position.
The result with ignored predicates is neither a subset nor a superset of that with the Haskell predicates.
It may accept an input that a predicate rejects, and it may reject a valid input, for example when an optional element reads a keyword as a name that a predicate would have refused.

`peg-hs parse --interpret --ignore-predicates` uses this setting.
The warnings go to the standard error in the same form as the other diagnostics, and do not change the exit status.
`--ignore-predicates` without `--interpret` is a usage error (exit status 2).
For a grammar that the interpreter accepts, the flag changes neither the outputs nor the exit status.

### JSON of a parse

`peg-hs parse --format json` writes the CST, the AST and the syntax errors as one JSON value to the standard output ([ADR 0105](adr/0105-json-output-of-the-parse-command.md)).
It is for reading the result of parsing with a grammar from tools in languages other than Haskell (editor extensions, checkers written in another language, and so on).
For every grammar without `%env` that the interpreter can interpret, and every input, the compiled path and the `--interpret` path write the same standard output and exit status.

The input is parsed with recovery from syntax errors, whether the grammar has failure labels or not.
In a grammar without labels, the input left over after the start rule, and the whole input when the start rule fails as a whole, become `ERROR` nodes (as in the case without recovery rules of [ADR 0021](adr/0021-error-recovery.md)).
The rule parsed is the rule of `--entry` when it is given, and the start rule otherwise; below, both are called the start rule.
It ends with exit status 0 when there is no syntax error, and with exit status 1 when there is one or more; in both cases it writes nothing to the standard error.
Errors of the grammar, files that cannot be read, input that is not UTF-8, usage errors and errors of GHC are reported on the standard error and in the exit status as with the other values of `--format`, and no JSON is written.
On both paths, peg-cli reads the input as UTF-8 before parsing, and reports input that is not UTF-8 as `not UTF-8 (at byte n)` and ends with exit status 1.
A byte order mark at the start of the input is skipped, and positions count the input after it.

The JSON is written on one line, with one line break at the end.
The top level is an object with the members `cst`, `ast` and `errors`, in this order.
`cst` is the root element: usually the node of the start rule, and an `ERROR` node that holds the whole input when the start rule fails as a whole ([ADR 0108](adr/0108-corrections-of-the-json-output-of-adr-0105.md)).
`ast` is the value of the start rule, and `null` when there are syntax errors.
`errors` is the array of the syntax errors, in the order of the starts of the ranges recovered from, and empty when there are none.

An element of the CST (a node or a token) is an object with the following members, in this order.

| Member | Value |
| --- | --- |
| `type` | The sort of the element: `"rule"` for a node of a rule, `"error"` for a node of recovery, `"token"` for a token |
| `kind` | The name of the kind, the same name that `--format cst` displays: the name of the rule for a node of a rule, `"ERROR"` for a node of recovery, the name of the rule for a token of a `%token` rule, and `"TEXT"` for a token that a terminal outside `%token` rules read |
| `label` | The label of the binding; `null` for an element without a binding |
| `range` | The range |
| `children` | Only nodes have it: the array of the children, empty when there are none |
| `text` | Only tokens have it: the text of the token |

Because of `type`, nodes of rules named `TEXT` or `ERROR` can be told apart from tokens and nodes of recovery.
A range is an object with the two positions `start` and `end`, in this order, and `end` is the first position not in the range.
A position is an object with `offset`, `line` and `column`, in this order.
`offset` counts UTF-8 bytes from 0, `line` counts from 1 and only LF starts a line, and `column` counts code points from 1.
A tab counts as one column too, regardless of `%tabstop`.

A syntax error is an object with the following members, in this order.

| Member | Value |
| --- | --- |
| `range` | The range recovered from |
| `label` | The name of the failure label; `null` for an error without a label |
| `message` | The string of `%message`; `null` when there is none |
| `expected` | The array of the expected tokens, in the ascending order of `Expected` (the same as `renderParseError`) |
| `rendered` | The one-line string that `renderSyntaxError` writes |

An expected token is an object with `kind` and `text`, in this order.
`ExpectedName` is `"name"` and the display name (the name of the rule or of `%expect`), `ExpectedLiteral` is `"literal"` and the literal as written in the grammar (with its quotes), `ExpectedClass` is `"class"` and the character class as written in the grammar, `ExpectedAny` is `"any"` and `null`, and `ExpectedEnd` is `"end"` and `null`.

The AST has the values that the grammar alone decides, and `null` for the values that only Haskell evaluation decides.
The shape of a value is as follows, by the type of the value.
The type of a value is decided by the table of expressions with values of [the notation](syntax.en.md#expressions-with-values) and by the classification of the rules without type annotations and actions ([ADR 0075](adr/0075-generated-types-for-rules-without-actions.md)).

| Type of the value | JSON |
| --- | --- |
| A generated type (including the rules that fall back to a generated type because their type is not decided) | An object with `type` (the name of the type), `constructor` (the name of the constructor) and `fields` (the array of the arguments), in this order |
| The type of a rule whose type is inferred | The shape of the value of the inferred type (not wrapped in a constructor) |
| `Text` (`$e`) | A string |
| A list (`e*`, `e+`) | An array, keeping the number of elements, each element in the shape of this table |
| `Maybe` (`e?`) | `null` for `Nothing`, and the shape of `v` for `Just v` |
| `e ^label`, a group with exactly one value | The shape of the inner value |
| `()` | `null` |
| Other types (rules with type annotations, rules with actions, rules of a grammar with `%syntax`, template calls) | `null` |

The last row is the values that only Haskell evaluation decides.
When such a value appears in `fields` or in an array, only its position is `null`, and the other values are written.
A list of a rule with a type annotation, `Foo*`, is an array of as many `null` as it has elements.
In addition, the value of a rule whose type is inferred, or of a group, is `null` at the positions where the shapes of the values of its alternatives differ ([ADR 0108](adr/0108-corrections-of-the-json-output-of-adr-0105.md)).
For example, the value of a rule whose alternatives are a text capture and a call of a rule annotated with `Text` is `null`, whichever alternative reads the input.
This is so that the two paths write the same JSON: a compiled value does not tell which alternative made it, and the interpreter does not compute the values of rules with type annotations.
The `type` of a value of the AST is the name of a Haskell type, and is not the `type` of an element of the CST (the sort of the element).
Likewise, the `kind` of an expected token is the sort of the expectation, and is not the `kind` of an element of the CST (the name of the kind).

Strings escape only `"`, `\` and the control characters (U+0000 to U+001F): `\n`, `\r` and `\t` in their short forms, and the other control characters as `\u00XX`.
The other characters are written in UTF-8 without escapes.
The depth of the nesting of the JSON is not limited, so a deep tree may hit the limit of depth of the reader's JSON parser.

The compiled path generates and compiles two modules.
For the CST and the errors, it uses the module of the grammar with `%syntax` added, as with the other values of `--format`.
For the AST, it uses the module of the grammar as written, with its `%module` replaced by a name that the build of `peg-hs parse` decides.
When the grammar has `%syntax`, or when the start rule has a type annotation or actions, it does not make the module for the AST, and `ast` is `null`.
With the two options of `Options` of `peg-codegen`, both modules have the recovering entry points even without labels, and the module for the AST also has the functions that turn the generated types and the values of the rules of the entry points into JSON.
`peg-hs gen` does not use these options, and its output does not change.
The executable gets the tree and the errors from `parseSyntaxRecover` of the module for the CST, and, when there are no errors, turns the value of `parseRecover` of the module for the AST into JSON.
The interpreter path gets the tree, the errors and the value with `interpretValueRecover`.
The functions that turn the CST and the errors into JSON, and the writing of JSON, are in `Peg.Runtime.Json` of peg-runtime, and both paths use the same functions.

### CBOR of a parse

`peg-hs parse --format cbor` writes the value that `--format json` writes for the same grammar and input as one CBOR data item (RFC 8949) to the standard output ([ADR 0107](adr/0107-cbor-output-of-the-parse-command.md)).
CBOR has the types of the data of JSON and is binary, so a large tree takes fewer bytes, and readers get the numbers without reading them from text.
The value is the same as that of [JSON of a parse](#json-of-a-parse), and CBOR is only another encoding of it.
No line break is written at the end.
The path (with or without `--interpret`), the way of parsing (with recovery), the exit status and the standard error are those of `--format json`.
When `--format json` writes no JSON (errors of the grammar, files that cannot be read, input that is not UTF-8, usage errors and errors of GHC), `--format cbor` writes nothing to the standard output either.
For every grammar without `%env` that the interpreter can interpret, and every input, the two paths write the same bytes and exit status.

A JSON value becomes CBOR as follows.
In this table, a major type and a simple value are those of RFC 8949.

| JSON | CBOR |
| --- | --- |
| An object | A map of definite length (major type 5), with text strings (major type 3) as keys, in the order of the members of the JSON |
| An array | An array of definite length (major type 4) |
| A string | A text string of definite length in UTF-8 (major type 3), its length counted in bytes |
| A number `n` of 0 or more | An unsigned integer (major type 0) with the argument `n` |
| A negative number `n` | A negative integer (major type 1) with the argument `-1 - n` |
| `false`, `true` | The simple values 20 (`0xf4`) and 21 (`0xf5`) |
| `null` | The simple value 22 (`0xf6`) |

The arguments of the integers and of the lengths are in their shortest forms, as in the Preferred Serialization of section 4.1 of RFC 8949.
The keys of a map are in the order of the members of the JSON, not in the order of the bytes of their encodings that section 4.2.1 of RFC 8949 (Core Deterministic Encoding Requirements) asks for, so the output is not always Deterministically Encoded CBOR.
The order is fixed, so the same value has the same bytes.
Indefinite lengths, tags, floating-point numbers, byte strings (major type 2) and simple values other than 20 to 22 are not used.
The JSON of a parse has no `false`, `true` or negative numbers, but the table decides them so that every value has its CBOR.

Both parse paths write CBOR to standard output incrementally via `Peg.Runtime.Cbor.Direct.hPutParseResultCbor` without applying the text encoding of the output handle ([ADR 0128](adr/0128-stream-cbor-output.md), [ADR 0144](adr/0144-direct-cbor-encoding-from-green-tree.md), [ADR 0147](adr/0147-separate-pure-cbor-builder-for-mimoid-entry.md)).
The compiled path runs the same executable as `--format json` and lets it write directly to the inherited standard output.
If encoding or writing fails midway, the output may contain an incomplete CBOR data item.

In `Peg.Runtime.Cbor.Direct`, `hPutCbor :: Handle -> Json -> IO ()` writes the same bytes as `Peg.Runtime.Cbor.renderCbor` to the supplied handle, and `hPutParseResultCbor :: Handle -> (SyntaxKind -> Text) -> SyntaxNode -> [SyntaxError] -> Maybe Json -> IO ()` writes the same bytes as `renderParseResultCbor` directly from the green tree without constructing an intermediate `Json` value.
The caller manages buffering and closes the handle.
peg-runtime implements these functions with a shared encoder and has no CBOR library dependency.
peg-hs has no CBOR reader.

### Parses without the AST

`peg-hs parse --interpret --no-ast` writes the JSON or the CBOR of a parse with `null` for `ast`, whether there are syntax errors or not, and does not parse the AST ([ADR 0135](adr/0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md)).
It is for the tools that read only the CST and the syntax errors: the interpreter path otherwise parses the input twice, once for the tree and the errors and once for the value of the AST.
With `--no-ast`, the interpreter path gets the tree and the errors with `interpretRecover` alone.
`cst`, `errors`, the exit status and the standard error are those without `--no-ast`, so the output differs from that of `--format json` or `cbor` only in `ast`, and only when there are no syntax errors.
`--no-ast` is a usage error (exit status 2) without `--interpret`, and with `--format cst` or without `--format` (which writes the CST of `--format cst`).
The output is the same as that of the formats `PEGHS_JSON_CST` and `PEGHS_CBOR_CST` of [libpeghs](#c-library-of-the-grammar-interpreter).

### C library of a grammar

`peg-hs ffi [options] GRAMMAR.hpeg -o DIR` writes the Haskell sources of a C library of a grammar to the directory `DIR`, so that a program in C or Rust can get the CBOR of [CBOR of a parse](#cbor-of-a-parse) by a function call, without starting a process ([ADR 0111](adr/0111-c-library-of-a-grammar-for-ffi.md)).
The user builds a static library from the sources with `ghc -staticlib`, and links it.
The grammar is fixed when the library is built, and the library does not read the grammar when it runs.
`peg-hs ffi` does not run `ghc`.

The command checks and generates the grammar as `peg-hs gen` does, and writes the following files.

- `DIR/src/<the path of %module>.hs`: the module generated from the grammar with `%syntax` added, with the entries with recovery. It is the first module of the compiled path of `peg-hs parse --format cbor`.
- `DIR/src/PegHsFfi/Ast.hs` (the module `PegHsFfi.Ast`): the module generated from the grammar as written, with the entries with recovery and the values of the JSON (`peg'jsonValue`). It is written only when the AST comes from the grammar: without `%syntax`, and when the start rule has no type annotation and no action.
- `DIR/src/PegHsFfi/Export.hs` (the module `PegHsFfi.Export`): the C entry points, as `foreign export ccall`s.
- The sources of peg-runtime: `DIR/src/Peg/Runtime.hs` and the files under `DIR/src/Peg/Runtime/`.
- `DIR/<prefix>.h`: the C header.

The same grammar and options write the same files with the same contents.
`DIR` is created if missing; files in it are overwritten, and other files are kept, such as a `PegHsFfi/Ast.hs` of a previous run.
`--prefix NAME` names the C functions, and takes a name of `[a-z_][a-z0-9_]*`; another name is a usage error (exit status 2), and so is a missing `-o`.
Without `--prefix`, the prefix is the name of `%module` in lower case with `_` for `.` (`calc_parser` for `Calc.Parser`); when it is not of `[a-z_][a-z0-9_]*`, the command writes a diagnostic that asks for `--prefix`, and exits with 1.
A grammar with `%env` is an error (`peg-hs ffi does not support grammars with %env`), and so is a `%module` of `PegHsFfi`, `Peg.Runtime` or a name that starts with `PegHsFfi.` or `Peg.Runtime.`, whose files would collide with the files the command writes.
The modules that the Haskell of the grammar imports are not checked.
When the command exits with 1 or 2, it does not create `DIR` and writes nothing to it; when a write fails partway, it exits with 1 and the files already written stay.

The header declares `hs_init` and `hs_exit` of the GHC runtime, and the two functions below.
It includes only `stddef.h` and `stdint.h`, not `HsFFI.h`, so a C program needs no include directory of GHC.
The library is for 64-bit systems, where `size_t` has the width of `CSize` of GHC.

```c
int <prefix>_parse_cbor(const uint8_t *input, size_t len,
                        uint8_t **out, size_t *out_len, size_t *error_offset);
void <prefix>_free(uint8_t *p);
```

`<prefix>_parse_cbor` parses `input[0..len)` with the start rule and returns one of these values.

| Value | Meaning |
| --- | --- |
| 0 | `*out` is the CBOR of `*out_len` bytes, the same bytes as `peg-hs parse --format cbor` writes for the same input. Syntax errors return 0 too, in the member `errors` of the CBOR |
| 1 | The input is not UTF-8. `*error_offset` is the byte offset of the first invalid byte, from 0, counted after a byte order mark at the start: `posOffset` of the position of the error that `decodeInput` of peg-runtime returns ([ADR 0093](adr/0093-utf8-bytestring-input.md)) |
| 2 | An invalid argument: `input` is NULL and `len` is greater than 0, or `out`, `out_len` or `error_offset` is NULL. Nothing else is done |
| 3 | The parse raised a synchronous Haskell exception, caught from the parse to the copy of the result |

When the value is not 0, `*out` is NULL and `*out_len` is 0 (when `out` and `out_len` are not NULL).
`input` NULL with `len` 0 is the empty input.
The function copies the input before it parses, so the caller may free the input after the call.
For a valid input, it computes the value with the same expressions as the main module of the compiled path of `peg-hs parse` (`parseSyntaxRecover`, `peg'jsonValue` only without errors, `parseResultJson` and `renderCbor`), evaluates the CBOR fully, and copies it to memory allocated with `mallocBytes`.
`<prefix>_free` frees a result with `free`, and does nothing for NULL.

The program calls `hs_init(NULL, NULL)` once before the first call and `hs_exit()` once after the last, and calls the library from one thread.
The behaviour before `hs_init` is not defined.
One process links the library of one grammar only: every library has the GHC runtime, peg-runtime and the modules `PegHsFfi`, and their symbols collide.
The entry is the start rule only, not the rules of `%entry`.
Shared libraries, 32-bit systems and Windows are not checked, and the exceptions that are asynchronous (such as the exhaustion of the stack or the heap) are not guaranteed to return 3.

[examples/ffi-rust](../examples/ffi-rust) links the library into a Rust program, in its `build.rs`.
Besides the static library, the link needs `iconv` and `ffi` on macOS, and `gmp`, `m`, `rt`, `dl` and `pthread` on Linux. On Linux, the code of GHC is not position independent, so the executable is linked with `-no-pie`.
CI checks on Linux that the program writes the same bytes as `peg-hs parse --format cbor` for several inputs.

### C library of the grammar interpreter

libpeghs is the grammar interpreter as a C library, so that a program in any language that calls C functions (C, Rust, the JVM, .NET and others) gets the results of a grammar passed as source text at run time, without GHC ([ADR 0113](adr/0113-c-library-of-the-grammar-interpreter.md)).
It is built from the private package `peg-clib` (`packages/peg-clib/`) and distributed in the GitHub Releases.
Unlike the library of [C library of a grammar](#c-library-of-a-grammar), it reads the grammar when it runs, holds any number of grammars in one process, may be called from several threads at once, and accepts `%env` grammars.
`peg-hs ffi` is unchanged.

The header `include/peghs.h` declares the following, and does not include `HsFFI.h`.

```c
typedef struct peghs_grammar peghs_grammar;

enum { PEGHS_JSON = 0, PEGHS_CBOR = 1, PEGHS_JSON_CST = 2, PEGHS_CBOR_CST = 3 };

int peghs_grammar_load(const uint8_t *request, size_t len, peghs_grammar **grammar,
                       uint8_t **diagnostics, size_t *diagnostics_len);
void peghs_grammar_free(peghs_grammar *grammar);
int peghs_parse(const peghs_grammar *grammar, const uint8_t *input, size_t len,
                int format, uint8_t **out, size_t *out_len);
void peghs_free(uint8_t *bytes);
const char *peghs_version(void);
```

Each function starts the threaded GHC runtime once, with `pthread_once`, with the RTS options `--install-signal-handlers=no -A64m` and no `argv`, so the handlers of signals such as `SIGINT` stay as they were.
With the default allocation area, the garbage collector takes about half the time of a parse that allocates hundreds of megabytes; the area of 64 MB, the same as that of the `peg-hs` executable (`-with-rtsopts=-A64m`), reduces that time ([ADR 0135](adr/0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md)).
The garbage collector is the copying GC, the default of GHC ([ADR 0158](adr/0158-default-libpeghs-to-the-copying-gc.md)).
The environment variable `GHCRTS` is read after these options and overrides them, so `GHCRTS=-A4m`, for example, makes the area smaller again.
`GHCRTS=--nonmoving-gc` selects the nonmoving GC, but a library built with GHC 9.10.3 can then hang forever, because of a bug in the runtime of that version.
The program does not call `hs_init` or `hs_exit`, and the runtime is not stopped.

`peghs_grammar_load` reads `request`, a JSON object in UTF-8.
It reads `grammar` (required, a string), `entry` (omitted, `null` or a string) and `imports` (omitted, or an object from paths to strings), as `parse` of the wasm does, and no other member.
The grammar is read with the predicates that cannot be interpreted ignored, as `--ignore-predicates` does.
With `entry`, the grammar parses from that rule of `%entry` instead of the start rule.

`peghs_parse` reads the input as UTF-8 after a byte order mark at the start, as `decodeInput` of peg-runtime does.
The result is the line that `peg-hs parse --interpret --ignore-predicates --format json` (with the same `--entry`) writes for the same input without the LF at the end, or the bytes that `--format cbor` writes.
`PEGHS_JSON_CST` and `PEGHS_CBOR_CST` give the same with `--no-ast` ([Parses without the AST](#parses-without-the-ast)): `ast` is always `null` and the AST is not parsed, and the return value, `cst` and `errors` are those of `PEGHS_JSON` and `PEGHS_CBOR` for the same input.
A library from before [ADR 0135](adr/0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md) returns -1 for the formats 2 and 3, and a program may then fall back to `PEGHS_JSON` or `PEGHS_CBOR`.

| Function | Value | Case | Written |
| --- | --- | --- | --- |
| `peghs_grammar_load` | 0 | The grammar is loaded | `*grammar`, and `*diagnostics`: a JSON array of the warnings of the ignored predicates, maybe empty |
| `peghs_grammar_load` | 1 | The grammar has errors, or `entry` is not in `%entry` | `*diagnostics`: a JSON array of the errors, the same as the `diagnostics` of `parse` of the wasm for the same grammar, `entry` and `imports` with `"predicates": "ignore"` |
| `peghs_grammar_load` | 2 | `request` is not a JSON object in UTF-8, or a member is missing or of another type | `*diagnostics`: `{"error": reason}` |
| `peghs_parse` | 0 | No syntax errors | `*out` |
| `peghs_parse` | 1 | Syntax errors | `*out` |
| `peghs_parse` | 2 | The input is not UTF-8 | `*out`: `{"error":"invalid UTF-8","offset":o,"line":l,"column":c}` in JSON or CBOR, with the position of the error of `decodeInput` |
| both | -1 | An invalid argument | nothing |
| both | -2 | A Haskell exception | nothing |

The reason of 2 is one of `the request is not UTF-8`, `the request is not JSON`, `the request has no grammar`, `grammar is not a string`, `entry is not a string or null` and `imports is not an object of strings`.
An argument is invalid when `grammar`, `out`, `out_len`, `diagnostics` or `diagnostics_len` is NULL, when `request` or `input` is NULL with a length other than 0, or when `format` is not one of 0 to 3.
A `request` of NULL and length 0 is the empty request, and gives 2; an `input` of NULL and length 0 is the empty input.
The lengths of the outputs are written with them; the outputs do not end with NUL, and are freed with `peghs_free` whatever the value.
`peghs_free(NULL)` and `peghs_grammar_free(NULL)` do nothing.
The results are evaluated fully before they are returned; the runtime stopping the process when memory runs out is not handled.
`peghs_version` returns `peghs <version>`, with the version of `peg-hs --version`, as a string that ends with NUL and is not freed.
One grammar may be passed to `peghs_parse` from any number of threads at once, and a process may load any number of grammars; freeing a grammar while another thread parses with it is not defined.

The archive `libpeghs-<version>-<platform>.tar.gz` (`x86_64-linux` and `aarch64-macos`) has the directory `libpeghs-<version>-<platform>/` with the following, made by `scripts/build-peghs.sh`.

- `include/peghs.h`
- `lib/libpeghs.a`: the static library, built with `-staticlib -threaded`.
- `lib/shared/`: `libpeghs.so` (`libpeghs.dylib` on macOS), built with `-shared -dynamic -threaded`, and all the `libHS*` shared libraries of GHC and the packages that it loads. Each looks for the others in its own directory (`$ORIGIN` on Linux, `@loader_path` on macOS), so the directory is used as a whole.
- `LICENSE`, `README.md`, and `licenses/` with the licenses of the packages in the libraries.

The packages in the libraries are only those reachable from the `build-depends` of `peg-clib` (`base`, `bytestring`, `text`, `containers`, `peg-runtime`, `peg-grammar` and `peg-lsp`).
The C libraries of the system, `libgmp` and `libffi` on Linux included, are not included.
Linking the static library needs `gmp`, `ffi`, `m`, `rt`, `dl`, `pthread` and `-no-pie` on Linux, and `iconv` and `ffi` on macOS.
A program built with GHC, and a process with another library that contains the GHC runtime (such as one made by `peg-hs ffi`), cannot use libpeghs, because the symbols of the runtime collide; Haskell programs use `Peg.Grammar.Interpret` directly.
Windows, musl and `wasm32` are not built.

CI builds both libraries on Linux and macOS, and runs the C programs of `packages/peg-clib/test/` with each (`scripts/test-peghs.sh`).
They compare the results with those of `peg-hs parse --interpret --ignore-predicates` for the grammars of `packages/peg-codegen/test/fixtures/`, the 50 entries of `packages/peg-codegen/test/random/Differential.txt` and the inputs of `packages/peg-clib/test/inputs/`.
For the same grammars and inputs, they compare `PEGHS_JSON_CST` and `PEGHS_CBOR_CST` with `PEGHS_JSON` and `PEGHS_CBOR`, and with `peg-hs parse --interpret --ignore-predicates --no-ast`.
They also check the boundary inputs, the invalid arguments, eight threads that make the first calls at once, an input nested 100,000 deep on a stack of 256 KiB, the handler of `SIGINT`, and the allocation area of 64 MiB and the copying GC without `GHCRTS`, the area and the GC that `GHCRTS` selects, and a runtime that the host has started before the first call.
The results are kept in `packages/peg-clib/test/expected/`, and the tests of the wasm compare its `parse` with `"predicates": "ignore"` with them.
[examples/peghs-c](../examples/peghs-c) links a C program with the static and the dynamic library, and runs it from a copy of `lib/shared/`.
On Linux, `peghs_parse` returns 0 or 1 for every valid input of the conformance tests of TOML and CommonMark, and 0 for every one of the 34 inputs of Lua, whose grammar loads without warnings (`scripts/conformance-peghs.sh`, [ADR 0114](adr/0114-conformance-of-six-languages-with-the-interpreter.md)).

### Parsers compiled with mimoid

A generated parser can be compiled with [mimoid](https://github.com/tett23/mimoid), a compiler backend that targets musl and `wasm32` among others, so that a program gets the parser of a grammar without the GHC runtime ([ADR 0136](adr/0136-compile-generated-parsers-with-mimoid.md)).
The path is limited to grammars with `%syntax` and labels, the grammars for which `peg-hs gen` defines `parseSyntaxRecover` ([ADR 0137](adr/0137-name-kinds-and-limit-the-mimoid-entry-to-grammars-with-labels.md)).

The entry of such a parser is `parseCborCst` of `Peg.Runtime.Entry`, which does not depend on the grammar.

```haskell
parseCborCst
  :: (Text -> (SyntaxNode, [SyntaxError]))  -- parseSyntaxRecover of the generated module
  -> (SyntaxKind -> Text)                   -- nameOfSyntaxKind of the generated module
  -> ByteString                             -- the input, in UTF-8
  -> (Int, ByteString)
```

It returns the code and the bytes of `PEGHS_CBOR_CST` of [libpeghs](#c-library-of-the-grammar-interpreter) for the same input: 0 without syntax errors, 1 with them, and 2 with the error value for an input that is not UTF-8.
A byte order mark at the start is skipped.
For valid UTF-8 inputs, `parseCborCst` encodes the CST and syntax errors with `Peg.Runtime.Cbor.Direct.renderParseResultCbor` (passing `Nothing` for `ast`), and for invalid UTF-8 inputs it encodes the error without parsing by calling `Peg.Runtime.Cbor.renderInvalidUtf8ErrorCbor` ([ADR 0153](adr/0153-switch-entry-to-direct-cbor-and-bump-mimoid.md)).
`Peg.Runtime.Cbor` remains a pure module that exposes `renderCbor`, `renderParseResultCborPure`, and `renderInvalidUtf8ErrorCbor` without importing `Foreign.*` or other restricted modules ([ADR 0147](adr/0147-separate-pure-cbor-builder-for-mimoid-entry.md), [ADR 0152](adr/0152-encode-pure-cbor-directly-from-green-tree.md)).
`scripts/gen-entry-binding.sh GENERATED.hs` writes the binding module `PegHsEntry` of a generated module, whose `peghs_parse_cbor_cst :: ByteString -> (Int, ByteString)` passes the two functions of the module to `parseCborCst`.

`scripts/build-mimoid-parser.sh GRAMMAR.hpeg OUT.mcor` generates the module of the grammar (with only `parseSyntaxRecover` and `nameOfSyntaxKind`) and the binding module, and compiles them with all `.hs` modules under `packages/peg-runtime/src` (including `Peg/Runtime/Cbor/Direct.hs`) by `mimoid-hs --emit mcor` into one MCOR, mimoid's intermediate representation that does not depend on the target ([ADR 0153](adr/0153-switch-entry-to-direct-cbor-and-bump-mimoid.md)).
`MIMOID_HS` names the `mimoid-hs` to use, which must be that of the one version of mimoid that the script supports; `scripts/build-mimoid-parser.sh --mimoid-rev` prints the commit of that version, currently `1a5382d5de3ea2524eae9316a2e36bf46745b841` ([ADR 0155](adr/0155-bump-mimoid-pin-to-1a5382d.md)).
The same grammar and the same versions give the same bytes.

CI compiles `parseCborCst` with GHC, with each grammar with `%syntax` and labels of `packages/peg-codegen/test/fixtures/` and `packages/peg-clib/test/grammars/`, and checks that the code and the bytes are those of `peg-hs parse --interpret --ignore-predicates --no-ast --format cbor` on the inputs of `packages/peg-clib/test/inputs/`, and those of libpeghs for the inputs that are not UTF-8 (`scripts/test-entry-parity.sh`).
The job `mimoid-parser` builds `mimoid-hs` at the supported version, builds the MCOR of those grammars and of the grammar of Emet, checks that two builds give the same bytes (`scripts/test-mimoid-reproducible.sh`), and compares the parsers compiled with mimoid (including `Peg/Runtime/Cbor/Direct.hs`) with libpeghs in the same way (`scripts/test-entry-parity.sh --mimoid`).
The job only reports its result and does not block a pull request.

### Tools for grammar files

peg-hs has tools for writing grammar files, as `peg-hs` commands and as editor support.
The commands are subcommands of the form `peg-hs <command>` ([ADR 0037](adr/0037-cli-subcommands.md)), and there are the following nine.

- **Generation** `peg-hs gen`: generates a Haskell module from a grammar ([ADR 0002](adr/0002-standalone-code-generator.md)). With `--target rust` (Phase 1 MVP, [ADR 0154](adr/0154-arena-backed-c-or-rust-codegen.md)), it instead generates a self-contained, `std`-only, `#![forbid(unsafe_code)]` index-based arena Rust parser module (default output extension `.rs`) with reusable `ParserArena::reset`, packrat memoization, error recovery, and direct `PEGHS_CBOR_CST` output (`ast: null`, exit codes `0`/`1`/`2`). In Phase 1, `--target rust` rejects parameterized rules and semantic predicates (`EPred`) unless `--ignore-predicates` is given. `--ignore-predicates` is valid only with `--target rust` (exit status 2 otherwise). Default Haskell generation is unchanged.
- **Formatting** `peg-hs fmt`: rewrites only white space and line breaks, and makes a grammar follow one fixed style. To end the arguments about style, it has no settings and no directives that stop formatting. It confirms that the meaning of the grammar does not change by formatting, by parsing the result of formatting again. `--check` only checks whether there is a difference, without rewriting ([ADR 0032](adr/0032-grammar-formatter.md))
- **lint** `peg-hs lint`: warns only about what the meaning of the grammar shows is always a problem, such as unreachable alternatives, labels without effect, and unused bindings. Because there are no false positives, users cannot add rules and cannot suppress warnings. A warning goes away when the grammar is fixed ([ADR 0033](adr/0033-grammar-linter.md)). Fixing the grammar as a warning says does not change the accepted input or the positions of errors. Removing an alternative as the warning about literal prefixes says removes tokens that never succeed from the expected things in the error messages ([ADR 0049](adr/0049-lint-false-positive-test-and-expected-sets.md)). Apart from warnings, it gives info about ways of writing that are not errors if left as they are but would be more concise if fixed. Info is displayed, marked as `info:`, only with `--verbose`, and it does not change the exit status. The rules are `omittable-unit-action`, which tells about an omittable `{ () }` of a rule whose type annotation is `()`; `omittable-identity-action`, which tells that an action that returns a bound value as it is (`e:Expr { e }`) can be omitted together with the binding; and `omittable-unit-annotation`, which tells about an omittable type annotation `A :: ()`. `omittable-identity-action` is not given for `%syntax` grammars, so as not to change the accessor functions of the syntax tree. The language server reports info as diagnostics of severity Hint ([ADR 0063](adr/0063-omit-unit-actions.md), [ADR 0065](adr/0065-omittable-identity-actions.md), [ADR 0066](adr/0066-omit-unit-type-annotations.md), [ADR 0067](adr/0067-lint-info-with-verbose.md))
- **Label insertion** `peg-hs label`: looks for positions that the check of label safety can show to be safe, and inserts labels of the form `^rulename_target` there. The candidates are the elements of a sequence that come after an element that always reads input; for each candidate, it places a provisional label, checks it, and keeps only those decided to be safe. The inserted labels do not change the accepted language. It puts the grammar with all the labels of the kept candidates through the same checks as `peg-hs gen`, removes the inserted labels that are warned about from the candidates, and repeats until no inserted label is warned about. Warnings about labels that were already there remain as they are. Therefore, `peg-hs gen` does not warn about the inserted labels. Both the decision of the candidates and the check after insertion are made on the grammar with the other labels removed, so this check should remove no label. The check is kept against oversights in the decision ([ADR 0087](adr/0087-other-labels-do-not-change-the-label-check.md)). The label insertion of the language server gives the same result ([ADR 0086](adr/0086-inserted-labels-pass-the-label-check.md)). It does not insert inside labels that have recovery rules or into rules called from there. It inserts into neither the earlier nor the later of the alternatives that are the same as another alternative of the same rule, which `peg-hs lint` warns about as `duplicate-alternative`. This is because inserting would make the warning about the duplicate go away ([ADR 0094](adr/0094-fixes-of-recovered-labels-duplicate-alternatives-and-incremental-quotes.md)). By default it only writes a list, and `--write` rewrites the file. It does not write recovery rules or `%recover` ([ADR 0054](adr/0054-automatic-label-insertion.md))
- **Parse display** `peg-hs parse`: parses input with a grammar and displays the AST (the values of actions) and the CST. It is for checking, while writing a grammar, how the generated parser reads input. It compiles the generated parser with the GHC on `PATH` (9.10 to 9.14) and runs it. A grammar that declares `%env` is not handled, because the value of the environment cannot be passed ([ADR 0036](adr/0036-parse-command.md), [ADR 0045](adr/0045-fixes-before-v0-1-0.md)). The working directory of the compilation is created with a random name under the temporary directory, with a single `mkdir`. On POSIX, its permissions are 0700 when it is created. When the name already exists (whether as a directory, a file, or a link), it does not use it and creates one with another name, and it ends with an error when it cannot create one in 100 tries. The working directory is removed regardless of whether the compilation succeeds and of exceptions. The cache directory of compiled parsers is under the user's cache directory, and it is assumed that only its owner can write it. In a cache directory that other users can write, `parse` would run an executable placed there ([ADR 0077](adr/0077-fixes-of-the-security-audit.md)). The compilation looks for modules only in the working directory, in the directories that `--ghc-arg` passes with `-i`, and in the packages, and not in the current directory; to use the modules in the current directory, pass `--ghc-arg -i.`. A relative path of `--ghc-arg -i` is resolved from the directory where peg-hs runs. Parsers cached before this rule are not used and are compiled again ([ADR 0157](adr/0157-isolate-ghc-import-path-of-parse.md)). `--format json` writes the CST, the AST and the syntax errors as one JSON value; its shape and the agreement of the two paths are as in [JSON of a parse](#json-of-a-parse) ([ADR 0105](adr/0105-json-output-of-the-parse-command.md)). `--format cbor` writes the same value as one CBOR data item, as in [CBOR of a parse](#cbor-of-a-parse) ([ADR 0107](adr/0107-cbor-output-of-the-parse-command.md)). With `--interpret`, it parses with the grammar interpreter without compiling and displays the CST. It does not look for `ghc` and does not create the cache directory. The standard output, the standard error output, and the exit status are the same as those of `--format cst` with the same grammar and input, and, with `--format json` or `--format cbor`, the same as those of the same format without `--interpret`. The default of `--format` is `cst`, and `--format json` and `--format cbor` can be used too. `--format ast`, `--format all`, and `--ghc-arg` are usage errors. `--entry` is limited to the rules of `%entry`. For a grammar that cannot be interpreted, it reports the interpreter's errors with their positions, adds that removing `--interpret` makes it compile and parse, and ends with exit status 1. A `%env` grammar is handled with `--interpret` only when the interpreter can interpret it. Even when a grammar can be interpreted, the interpreter is not used without `--interpret` ([ADR 0090](adr/0090-grammar-interpreter-without-ghc.md)). `gen`, `parse`, and `test` read and use the libraries that the grammar imports. The key of the cache of compiled parsers includes, in addition to the text of the grammar, the paths and texts of the libraries in the order of `%import` ([ADR 0092](adr/0092-import-rules-from-other-grammars.md))
- **Example tests** `peg-hs test`: parses examples of input of a grammar and compares the results with the expectations. It is for the author of a grammar to check, after fixing the grammar, that it still accepts or rejects the earlier inputs in the same way. The examples of `NAME.hpeg` are in the neighboring directory `NAME.cases`, and an example is two files: the input `X.in` and the expectation `X.cst` or `X.err`. The input is the bytes as they are, without escapes or delimiters; the final line break is part of the input too; and it is read as UTF-8, skipping a leading byte order mark. `X.cst` expects acceptance and a syntax tree in the form of `peg-hs parse --format cst`, and `X.err` expects rejection and a one-line error in the form of `renderParseError`. An empty `X.err` checks only that the input was rejected, and does not compare the position and the expected tokens. Whether the expectation file ends with a line break is not compared. The examples in `NAME.cases/RULE` are parsed with the rule `RULE` of `%entry`. An input with both expectations, an expectation without an input, a directory with a name not in `%entry`, and a directory at the second level are errors, and files with other extensions are ignored. There is no option to choose where the examples are. Grammars are chosen in the same way as `fmt` and `lint`: of the grammars found by searching, those without `NAME.cases` are skipped, and a named grammar without `NAME.cases` is an error. Passing examples are not displayed; failing examples are written to the standard output, and at the end the numbers of examples are written in the form `3 passed, 1 failed`. When there is a failing example or an example without an expectation, it ends with exit status 1. `--accept` writes the expectation files from the results instead of comparing, and removes the other expectation. An empty `X.err` of a rejected example is left empty, and a file that matches the result is not rewritten. The examples are parsed with the interpreter without GHC, and a grammar that the interpreter cannot handle is compiled and parsed as with `peg-hs parse`. Which of the two parses is decided only by the grammar, and does not change with whether `ghc` is present. A `%env` grammar is tested only when the interpreter can handle it, and is an error otherwise. The AST and the results of the recovering mode are not compared ([ADR 0091](adr/0091-grammar-test-command.md))
- **Handling of libraries**: `peg-hs lint` checks a root grammar with its imports resolved and reports only the warnings and info inside the root grammar, and it checks a library alone and reports the warnings and info inside it. Even when it searches directories, the warnings of a library are written only once. `peg-hs fmt` formats each file and does not resolve imports. `peg-hs label` decides candidates on the grammar with its imports resolved, inserts labels only into the rules of the root grammar, and does not rewrite the files of libraries ([ADR 0092](adr/0092-import-rules-from-other-grammars.md))
- **Language server** `peg-hs lsp`: starts an LSP (Language Server Protocol) language server on the standard input and output. It provides diagnostics, formatting, semantic tokens, go to definition, find references, hover, and document symbols. As code actions, it offers "add labels", which inserts the same labels as `peg-hs label` one by one or all at once, and "add `%recover`", which adds `%recover` and a skeleton of a recovery rule to a label without a recovery rule ([ADR 0054](adr/0054-automatic-label-insertion.md)). It also offers a code action that writes out the default constructor name for an alternative without `@name` in a rule that generates a type. Hover shows the inferred type for a rule whose type is inferred, the declaration of the generated type for a rule that generates a type, and the type of the constructor for `@name`, and it shows `()` only for `()` rules ([ADR 0075](adr/0075-generated-types-for-rules-without-actions.md)). It works on the recovered syntax tree, even for a document with errors in the middle of an edit ([ADR 0035](adr/0035-language-server.md)). When typing is faster than the checks and notifications of changes arrive one after another, it reads all the notifications that have arrived, then checks only the last version of each changed document and sends the diagnostics. It does not send the diagnostics of the intermediate versions. Messages are processed in the order in which they arrive, and requests are answered with the latest version at that time. The summary (the result of the recovering parse) and the diagnostics of the same version are computed only once ([ADR 0070](adr/0070-faster-checks-in-the-language-server.md)). Documents are synchronized in the form that receives only the changed parts (`TextDocumentSyncKind.Incremental`), and the range of a change is interpreted in the language server's unit of positions (UTF-16 or UTF-8). The parse of each version divides the document into fragments of top-level elements and reuses the results of the fragments that have not changed since the previous version. The result is the same as the result of parsing the whole document at once, and the diagnostics of a version with syntax errors are computed from the parse of the whole. The target is that, with a grammar of the size of Golem, the diagnostics of one edit and the request of semantic tokens after an edit each take 16 ms or less ([ADR 0071](adr/0071-incremental-parsing-in-the-language-server.md)). 16 ms approximates one frame at 60 FPS ([ADR 0103](adr/0103-performance-budgets-as-an-exception-to-adr-0007.md)). The budget is placed in [`docs/budgets.md`](budgets.md) as: for each operation, the largest of the medians of the 6 cases that edit the beginning, the middle, and the end with the Memo and Golem grammars is 16 ms or less, and it is decided by the measurement in the CI of pull requests ([ADR 0102](adr/0102-judge-performance-budgets-in-ci.md)). The size of messages has limits. The header is limited to 64 KiB (65536 bytes) including the final empty line, and the body (`Content-Length`) to 64 MiB (67108864 bytes). The number of bytes buffered for a message that has not fully arrived does not exceed the sum of the two. When the end of the header is not found within 64 KiB, or when `Content-Length` exceeds 64 MiB, the language server writes the reason to the standard error output and ends with exit status 1. It does not skip and continue, because it cannot know where the next message begins ([ADR 0077](adr/0077-fixes-of-the-security-audit.md)). When the nesting of `[` and `{` outside strings in the JSON of a body exceeds 256 levels, it is rejected by a linear scan before parsing, answered with the error `-32700` in the same way as a body that is not JSON, and the server goes on to the next message. Opening a grammar whose nesting exceeds the limit of depth returns that error as a diagnostic, and a request of formatting is answered with an empty edit ([ADR 0080](adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)). The only files that the language server reads are the libraries that a grammar with a `file://` URI imports. It reads, without following links, the `.hpeg` files under the directory of the root grammar whose paths pass the lexical check of paths. The reading is in the input and output part outside the pure state machine; for libraries open as documents, it uses their text and does not read them from the disk. `%import` in a grammar with another URI (such as `untitled:`) is an error `imports need a file: save the grammar first`. The diagnostics of a root grammar whose positions are in a library are given on the line of `%import` in the form `lex/Ident.hpeg:3:5: message`, and an open library gets the diagnostics of the check by itself. A position in the root grammar mentioned by a library diagnostic uses the decoded final URI segment for the root name ([ADR 0096](adr/0096-file-names-of-positions-in-messages.md)). When an open library changes, the open grammars that import it are checked again. Changes on the disk to libraries that are not open are not reflected until the grammar is opened again or edited. Go to definition works from a reference to an imported rule to its definition in the library, and hover shows the inferred type and the generated type for imported rules too ([ADR 0092](adr/0092-import-rules-from-other-grammars.md))
- **C library** `peg-hs ffi`: writes the Haskell sources of a C library of a grammar and its C header, for programs in C and Rust; see [C library of a grammar](#c-library-of-a-grammar) ([ADR 0111](adr/0111-c-library-of-a-grammar-for-ffi.md))
- **Help** `peg-hs help`: displays the list of commands, and `peg-hs help COMMAND` displays the description of that command

The `peg-hs` executable is built with `-threaded -rtsopts` and `"-with-rtsopts=-A64m"`, and uses the copying GC by default.
`+RTS --nonmoving-gc -RTS` or `GHCRTS=--nonmoving-gc` selects the nonmoving GC ([ADR 0146](adr/0146-reduce-stw-gc-pauses.md)).
With an executable built with GHC 9.10.3, every command, `peg-hs lsp` included, can then hang forever, because of a bug in the runtime of that version ([ADR 0158](adr/0158-default-libpeghs-to-the-copying-gc.md)).

When no file is specified, `fmt` and `lint` take all the `.hpeg` files found recursively from the current directory.
The extension of grammar files is `.hpeg`. The former extension `.peg` overlaps with other PEG tools, so the search does not look for it, but a file passed directly is handled whatever its extension. The language name in editors is also `hpeg` ([ADR 0050](adr/0050-hpeg-extension.md)).
Directories whose names begin with `.` and directories named `dist-newstyle` are not followed ([ADR 0032](adr/0032-grammar-formatter.md)).
The search silently skips symbolic links, both to files and to directories, without following them. The search looks only inside the directory where it starts, and it terminates even when there are cyclic links. A file named in the arguments is read and written through the link even when it is a link. A named directory is the start of the search through the link even when it is a link, but the links inside it are not followed ([ADR 0077](adr/0077-fixes-of-the-security-audit.md)).

Every command follows these conventions ([ADR 0037](adr/0037-cli-subcommands.md), [ADR 0045](adr/0045-fixes-before-v0-1-0.md), [ADR 0046](adr/0046-docs-cli-and-ci-before-v0-1-0.md)).

- **Destination of output**: results are written to the standard output, and errors and warnings to the standard error output. Errors of grammars are written in the form `file:line:column: error: message`, and warnings in the form `file:line:column: warning: message`
- **Exit status**: success is 0; when a check finds a problem (an error in a grammar, a lint warning, a difference of `fmt --check`, a failure of the parse of `parse`, a failing example of `test`, a failure to read or write a file, a grammar that `ffi` does not support, a default prefix of `ffi` that is not of `[a-z_][a-z0-9_]*`) it is 1; a usage error (an unknown command or option, missing arguments, an option value of a wrong form such as a `--prefix` of `ffi`) is 2
- **Character encoding**: files of grammars, inputs, and generated modules are read and written in UTF-8, regardless of the locale. A leading byte order mark (BOM) is skipped. Grammars and generated modules are source code, so there is no option to choose the character encoding
- **File errors**: a file that cannot be read or written is reported in one line, such as `peg-hs: cannot read FILE: no such file`, saying which file failed, whether in reading or in writing, and why, with a hint on how to fix it. `fmt` and `lint` report a file that cannot be read and continue with the remaining files
- **Options**: an option that takes a value accepts both the forms `--name value` and `--name=value`
- **Help and error messages**: the help of each command is written in the order of usage, description, options, and examples, and contains at least one example. A usage error comes with a pointer to `peg-hs help COMMAND`. When an unknown command is spelled close to a known command, the candidate is shown

In editors, the four of the language server, lint, formatting, and syntax highlighting are available.
The style of formatting is fixed to one, so formatting on every save is the default ([ADR 0069](adr/0069-richer-highlighting-and-format-on-save.md)).
As editor support, the following are in `editors/` of the repository.

- **Highlight annotations**: `%highlight` records the category of a rule in the grammar. The grammar reader validates category names, duplicate annotations and rule names. Highlighting uses its own imported-rule set, so annotations on imported rules do not alter the generated parser ([ADR 0124](adr/0124-generate-highlighting-definitions.md))
- **Generated highlighting**. `peg-hs highlight --format ranges --input FILE` writes UTF-8 byte offsets and categories. It tries candidates in definition order, strips actions and bindings, and applies the documented approximation to semantic predicates. A labelled failure ends the candidate and proceeds to the next candidate. `--format textmate` generates a TextMate grammar. It diagnoses matches that may read across lines, match empty input, or change behaviour when a labelled failure is erased, while allowing dead predicate branches, single-line delimited matches, labels whose subsequent alternatives cannot match at that position, and embedded regions with nested delimiters and string/char literals. An inferred rule that cannot be emitted is skipped with a warning. When a delimiter is still missing, TextMate can color an open region to the end of the document. `--format tree-sitter` writes a lexical tree-sitter grammar to a directory (`tree-sitter-NAME/` by default): `grammar.js`, an external scanner `src/scanner.c`, `queries/highlights.scm`, `queries/injections.scm` and `tree-sitter.json`. The scanner matches the rules with the same semantics as `--format ranges`, so it also emits the rules that TextMate cannot. Each category is a node, a nested range is a nested node, and the content of an `embed` rule is injected as its language. peg-hs does not write `src/parser.c`; run `tree-sitter generate` in the directory. The editor grammars for `.hpeg` in `editors/` are generated from `packages/peg-grammar/grammar/Peg.hpeg`. See [ADR 0124](adr/0124-generate-highlighting-definitions.md), [ADR 0130](adr/0130-limit-textmate-equivalence-to-supported-inputs.md) and [ADR 0143](adr/0143-extend-highlighting-for-self-hosted-grammar.md).
- **Syntax highlighting**: TextMate and tree-sitter grammars. The argument of `%import` is distinguished as a path: `@string.special.path` in tree-sitter and `string.other.path.hpeg` in TextMate ([ADR 0092](adr/0092-import-rules-from-other-grammars.md)). Haskell fragments inside actions and verbatim blocks are colored by the Haskell grammar ([ADR 0034](adr/0034-syntax-highlighting.md)). The tree-sitter grammar reads the content of verbatim blocks with the same boundaries as `peg-hs gen` ([ADR 0045](adr/0045-fixes-before-v0-1-0.md)). Brackets, the delimiters of actions and verbatim blocks, the `:` of bindings, the `,` of template arguments, and the `^` of labels are colored too, and the arguments of directives distinguish rule names, labels, module names, and names of language extensions. The names of captures follow the conventions of nvim-treesitter and Helix ([ADR 0069](adr/0069-richer-highlighting-and-format-on-save.md)). Constructor names (`@name`) and the class names of `%deriving` are distinguished too. In tree-sitter, constructor names are `@constructor`, classes are `@type`, and `@` is `@punctuation.special`; in TextMate, they follow the scopes of constructors and classes of the Haskell grammar of VS Code (`constant.other`, `storage.type`) ([ADR 0075](adr/0075-generated-types-for-rules-without-actions.md))
- **Folding, indentation, definitions and references of names**: tree-sitter queries. They fold a rule with its type annotation and definition together, verbatim blocks, and multi-line actions, and they indent the lines of continued alternatives to the column of the `<-` of the definition. Rule definitions, rule references, and bindings are marked as definitions and references of names ([ADR 0069](adr/0069-richer-highlighting-and-format-on-save.md))
- **semantic tokens**: the language server returns the kinds of rules, bindings, labels, and so on ([ADR 0035](adr/0035-language-server.md)). Rule names in the arguments of directives are `function`, labels are `decorator`, and the argument of `%module` is `namespace`; nothing is returned for brackets and delimiters ([ADR 0069](adr/0069-richer-highlighting-and-format-on-save.md)). Constructor names are `enumMember`, and the class names of `%deriving` are `type` ([ADR 0075](adr/0075-generated-types-for-rules-without-actions.md))
- **VS Code extension**: it contains the TextMate grammar, launches the language server, and enables formatting on save (`editor.formatOnSave`) for the language `hpeg` by default. It is installed from the repository ([ADR 0034](adr/0034-syntax-highlighting.md), [ADR 0035](adr/0035-language-server.md), [ADR 0069](adr/0069-richer-highlighting-and-format-on-save.md)). minimatch, on which vscode-languageclient depends, is overridden with npm's `overrides` to 11.0.1 or later, which fixed a known DoS. `makeRe()`, which minimatch 11 removed, is called only by the features in which a language server sends glob patterns (file operations, filters of diagnostics, notebook documents), and the language server of peg-hs declares none of them ([ADR 0077](adr/0077-fixes-of-the-security-audit.md)). The setting `peg-hs.path`, which points at the executable of the language server, has the scope `machine` and is decided only by the user's settings. Workspace settings cannot override it. The language server only reads grammars and the libraries that they import and does not run the Haskell of grammars, so the extension declares `capabilities.untrustedWorkspaces` as `limited` and starts the language server with the `peg-hs.path` of the user's settings even in an untrusted workspace. `restrictedConfigurations` lists `peg-hs.path` ([ADR 0080](adr/0080-fixes-of-the-security-audit-of-2026-11-07.md))

Neovim and Helix are used by configuring the tree-sitter grammar and the language server.
In Neovim, nvim-treesitter can install the tree-sitter grammar from a release tag on GitHub without cloning ([ADR 0074](adr/0074-neovim-tree-sitter-from-github.md)).
The configurations in the README include the configuration for formatting with the language server on save ([ADR 0069](adr/0069-richer-highlighting-and-format-on-save.md)).
The records of the manual checks of each editor are in `docs/editors/` ([ADR 0044](adr/0044-release-v0-1-0.md)).

## Notation of grammar definitions

The notation is based on Ford's PEG notation, with type annotations and semantic actions added.
The settled notation is defined in [ADR 0004](adr/0004-peg-notation.md), and the guide for users is in [docs/syntax.en.md](syntax.en.md).
The Japanese version of the guide is in [docs/syntax.md](syntax.md).

```
%module Example.Parser

%{
import Data.Text (unpack)
}%

# Addition expressions
Expr :: Int
Expr <- l:Expr '+' r:Term { l + r }
      / Term

Term :: Int
Term <- ds:$[0-9]+ { read (unpack ds) }
```

A rule is written as a pair of a type annotation (`::`) and a definition (`<-`), and each alternative is given an **action** (an expression that makes the value of the alternative when it succeeds) as a Haskell expression in braces.
The results of subexpressions are referred to by bindings `name:`, and the consumed input itself is taken as `Text` by a `$` capture.
An action can refer to the range consumed by the alternative with the implicit reserved binding `_span` ([ADR 0008](adr/0008-source-positions.md)).
An alternative without an action returns the value of its element as it is when exactly one element has a value.
In a rule whose type annotation is `()`, an alternative with no element that has a value other than `()` can omit the action too, and its value is always `()` ([ADR 0063](adr/0063-omit-unit-actions.md), [ADR 0064](adr/0064-unit-rules-always-return-unit.md)).
An alternative without elements (the empty alternative after `S <- 'a' /`) cannot omit its action even in a rule whose type annotation is `()`, and its action is written as in `{ () }`.
Type annotations can be omitted. The type of a rule without a value and without a type annotation is `()`, and it is treated in the same way as a rule with the type annotation `()`. Parameterized rules and templates cannot omit their type annotations, because the type annotation is the only place to declare their arguments ([ADR 0066](adr/0066-omit-unit-type-annotations.md)).
In a `%syntax` grammar, the value of an alternative without an action in a rule without a type annotation is `()`, whatever the number and the types of the elements with values ([ADR 0068](adr/0068-untyped-rules-in-syntax-grammars.md)).
In a grammar without `%syntax`, a rule with neither a type annotation nor actions infers its type from the values, or generates a type and constructors. The name of a constructor is `@name` at the end of the alternative, and the classes that the generated type derives are specified with `%deriving` ([ADR 0075](adr/0075-generated-types-for-rules-without-actions.md)).
The module name is declared with the `%module` directive, and imports and helper functions are written in a **verbatim block** `%{ ... }%` (Haskell code copied into the generated module as it is).
A comment runs from `#` to the end of the line.

## Distribution and versions

Six packages are published: peg-runtime, peg-grammar, peg-codegen, peg-lsp, peg-cli, and peg-hooks ([ADR 0009](adr/0009-hackage-publication.md), [ADR 0044](adr/0044-release-v0-1-0.md), [ADR 0085](adr/0085-generate-modules-in-the-build-with-setup-hooks.md)).
peg-lsp is published because peg-cli depends on it, so that peg-cli can be installed from Hackage.
Therefore, the API of the language server is subject to the PVP too.
The package of the conformance tests, peg-conformance, is not published.
The editor grammars and the VS Code extension are distributed in `editors/` of the repository.
The TextMate and tree-sitter grammars are also put into the archive of the grammars in the GitHub Releases (`peg-hs-editors-<version>.tar.gz`) and into `editors/` of the archives of the executables. The tree-sitter grammar contains the generated parser (`src/`) and the queries. `scripts/pack-editors.sh` makes the contents of the archive ([ADR 0073](adr/0073-editor-grammars-in-releases.md)).

Versions follow the PVP (Haskell Package Versioning Policy).
Until 1.0, versions are 0.x, and changes that break compatibility are shown by raising x ([ADR 0009](adr/0009-hackage-publication.md)).
The conditions for 1.0 are the completion of self-hosting and real use in Golem.
Changes of `Peg.Runtime.Internal`, which generated modules use, are also treated as changes that break compatibility ([ADR 0046](adr/0046-docs-cli-and-ci-before-v0-1-0.md)).

The six packages are released with the same version ([ADR 0044](adr/0044-release-v0-1-0.md)).
This removes the work of thinking about which versions go together, and the versions of packages without changes are raised too.
A release tag is `v` followed by the upper three components of the cabal version (`v0.1.0` for `0.1.0.0`).
The fourth component is used for re-releases without a tag.
A pre-release tag has a mark after `-`, such as `v0.1.0-rc1`, and its cabal version is the same as the part before `-` (`0.1.0.0`).
This is because PVP versions cannot express rc.

A release is published as a GitHub Release, with the source archives and the Haddock archives of the six packages (including peg-cli, which has only an executable; [ADR 0048](adr/0048-release-commands-and-haddock-of-peg-cli.md)), the executables of `peg-hs` (Linux x86-64 and macOS arm64), the archive of the editor grammars, the wasm (`peg-hs.wasm`), the archives of libpeghs (`libpeghs-<version>-x86_64-linux.tar.gz` and `libpeghs-<version>-aarch64-macos.tar.gz`; [C library of the grammar interpreter](#c-library-of-the-grammar-interpreter)), and their checksums attached.
Release notes divide the changes into "Added", "Changed", "Removed", "Fixed", and so on, and each change comes with links to its commits and ADRs.
Each package records the changes of each version in an English `CHANGELOG.md`.

Publication to Hackage is done by a person after checking the contents of the Release.
This is so that the credentials of Hackage are not placed in CI.
For a pre-release, nothing is uploaded to Hackage, not even a candidate ([ADR 0058](adr/0058-no-hackage-candidates-for-pre-releases.md)).
For a final version, it is first uploaded as a candidate to check how it is displayed, and then published.
This is because a version once published on Hackage cannot be withdrawn.

### wasm

Grammar analysis, generation, and formatting are built into a WASI preview1 reactor wasm and attached to releases with the name `peg-hs.wasm` ([ADR 0078](adr/0078-grammar-analysis-in-wasm.md)).
The name does not contain the version. Versions are distinguished by tags.
In a Web Worker of a browser or in Deno, it does the same as `peg-hs gen` and `peg-hs fmt` for a grammar passed as text.
Input text is parsed with the grammar interpreter that does not use GHC ([ADR 0090](adr/0090-grammar-interpreter-without-ghc.md)).

- **Exports**: `memory`, `_initialize`, `hs_init`, `malloc`, `free`, `analyze`, `format`, `parse`. The caller calls `_initialize` and `hs_init(0, 0)` once each, in this order, and then calls `analyze`, `format`, and `parse`.
- **Passing**: a request is passed as the start and the length of a region in which JSON is written in UTF-8. A response is a newly allocated region whose first 4 bytes are the length (little-endian), followed by the JSON (CBOR for a `parse` request whose `format` is `"cbor"`). The caller frees it with `free`. Haskell exceptions are caught and returned as `{"error": ...}` (a CBOR map for a `parse` request whose `format` is `"cbor"`). When the length is negative, or when the sum of the start and the length exceeds the size of the linear memory, the request is not copied and `{"error": "the request is outside the memory"}` is returned. When the nesting of `[` and `{` outside strings in the JSON of the request exceeds 256 levels, `{"error": ...}` is returned in the same way as for a request that is not JSON ([ADR 0080](adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)).
- **`analyze`**: returns the errors and warnings, the syntax tree of the grammar as written, the declarations of the generated types, and the generated module. The module is byte-for-byte the same as the file that `peg-hs gen` writes for the same request. The libraries that the grammar imports are passed in `"imports"` of the request as a map from paths to texts. Omitting it means an empty map, and a path not in the map is an error `cannot import P: no such file`. The wasm does not read files. Errors and warnings inside a library have the path of `%import` in `"file"` ([ADR 0092](adr/0092-import-rules-from-other-grammars.md)). The optional `"sourceName"` names the root grammar in embedded positions and defaults to `Grammar.hpeg`. A node of the syntax tree is an object of one shape that has a kind, a position, a short string, and a list of children.
- **`format`**: returns the same result of formatting as `peg-hs fmt`.
- **`parse`**: takes the texts of a grammar and of input, and an optional name of a rule of `%entry`, and parses with the interpreter. The response has the errors of the grammar and the interpreter (in the same form as the errors of `analyze`), whether the input was accepted, the error on rejection (the line, the column counted in code points, the UTF-8 byte position, the expected things, the thrown label, and the message of `renderParseError`), and the CST on acceptance. Nodes and tokens of the CST are objects of one shape that have the name of the kind, the range of byte positions, the name of the binding, the string of the token, and a list of children. The response of this form does not recover from syntax errors ([ADR 0090](adr/0090-grammar-interpreter-without-ghc.md)). The optional `"sourceName"` names the root grammar in diagnostics, as with `analyze`. Libraries are passed in `"imports"`, as with `analyze` ([ADR 0092](adr/0092-import-rules-from-other-grammars.md)).
- **The formats of `parse`**: the request may have `"format"`, one of `"tree"`, `"cst"`, `"json"`, and `"cbor"`. Omitting it or `null` means `"tree"`, the response above, which does not change. The other three have the same errors of the grammar as `"tree"` and return what `peg-hs parse --interpret --format cst`, `json`, and `cbor` write for the same grammar, input, entry, and libraries: `"cst"` is the JSON object of `diagnostics`, `output` (the tree on the standard output, as characters), and `message` (the line on the standard error); `"json"` is `{"diagnostics":D,"result":R}` with the JSON of `--format json` without its last newline as `R`; `"cbor"` is the CBOR map of `diagnostics` and `result` with the bytes of `--format cbor` as the value of `result`. The result, the output, and the message are `null` when the grammar has errors. A `format` that is not one of the four gets the JSON `{"error": "format is not one of tree, cst, json or cbor"}`. `format` is read first: once it is `"cbor"`, the errors of the rest of the request and the exceptions are the CBOR map `{"error": ...}`. The first byte of a response tells JSON (`{`, 0x7B) from CBOR (0xA1 or 0xA2) ([ADR 0112](adr/0112-output-formats-of-the-wasm-parse.md)).
- **Predicates of `parse`**: the request may have `"predicates"`, which is omitted, `null` or `"ignore"`; another value is the error `predicates is not "ignore" or null`. `"ignore"` reads the grammar with the predicates that cannot be interpreted ignored, as `peg-hs parse --interpret --ignore-predicates` does, in all four formats ([ADR 0113](adr/0113-c-library-of-the-grammar-interpreter.md)). With warnings only, `diagnostics` has the warnings and the other members are those without warnings. With errors, the warnings of the ignored predicates come before the errors when the grammar reached the stage that makes the interpreter, and the other members are `null` as before. The playground passes `"predicates": "ignore"` with the format `"json"` or `"cbor"`.
- **import**: only `args_get`, `args_sizes_get`, `environ_get`, `environ_sizes_get`, `clock_time_get`, `clock_res_get`, `random_get`, `fd_write` (only the standard output and the standard error), and `proc_exit` of `wasi_snapshot_preview1` may be imported. The 13 functions outside this list (files and polling) that the GHC runtime and the C library import are replaced after the build with functions inside the wasm. The replaced functions return an error number without reading their arguments: `EBADF` (8) for `fd_prestat_get`, and `ENOSYS` (52) for the others ([ADR 0079](adr/0079-stub-wasi-imports-outside-the-contract.md)).

The wasm is built from the private package `peg-wasm` (`wasm/`) by `scripts/build-wasm.sh`, with the ghc-wasm-meta toolchain at a pinned commit.
The shapes of the requests and responses are written in the WebAssembly section of the README.

## What was deliberately not adopted

The following were dropped after consideration.
The reasons for each are recorded in the corresponding ADR.

- **Seed-growing of Warth et al. (the OMeta family)**: there are known counterexamples in which associativity breaks with indirect left recursion, and the grounds for its correctness are weak. peg-hs takes bounded left recursion, which has formal semantics ([ADR 0001](adr/0001-bounded-left-recursion.md)).
- **Static elimination of left recursion**: removing left recursion by transforming the grammar changes the shape of the syntax tree, so it needs reassociating actions to be composed, which is not compatible with typed actions ([ADR 0001](adr/0001-bounded-left-recursion.md)).
- **A Template Haskell quasiquoter**: the generator is provided as a standalone command. The core of generation is designed as pure functions, so a TH front end can be added later ([ADR 0002](adr/0002-standalone-code-generator.md)).
- **Parsers that return only syntax trees**: generated parsers return typed ASTs directly ([ADR 0003](adr/0003-typed-semantic-actions.md)). The lossless syntax tree is added as another entry point only for grammars with `%syntax` ([ADR 0019](adr/0019-lossless-syntax-tree.md)).
- **Rewriting syntax trees**: syntax trees are for reading, and no API for rewriting them is made. A formatter reads a syntax tree and makes a new string ([ADR 0019](adr/0019-lossless-syntax-tree.md)).
- **Mutable user state**: Parsec-style state breaks the premise of memoization that evaluating the same rule at the same position returns the same result. It is replaced by the parse environment, which does not change during a parse, and parameterized rules ([ADR 0012](adr/0012-context-sensitive-extensions.md)).
- **Side effects in actions**: semantic actions are limited to pure Haskell expressions. The growth of left recursion may run an action more than once, so side effects would break the semantics.
- **Incremental parsing and streaming parsing**: the input is a `Text` held whole in memory.
- **Automatic error recovery**: there is no recovery in which the generator looks for synchronization positions automatically, no implicit insertion of labels by the generator, and no automatic generation of recovery rules. The author of the grammar decides the positions of recovery with labels and recovery rules ([ADR 0021](adr/0021-error-recovery.md), [ADR 0054](adr/0054-automatic-label-insertion.md)).
- **Annotations of associativity and precedence**: yacc-style `%left` `%prec` are not introduced. Left recursion can be written, so associativity can be expressed by the shape of the grammar.
- **Settings of formatting and lint**: there are no settings that change the style of formatting and no settings that add or turn off lint rules ([ADR 0032](adr/0032-grammar-formatter.md), [ADR 0033](adr/0033-grammar-linter.md)).
- **Recording the version of peg-hs in generated modules**: if it were written, every generated file would change with every version. The range of versions of peg-runtime, which changes only when compatibility breaks, is written instead ([ADR 0046](adr/0046-docs-cli-and-ci-before-v0-1-0.md)).
- **Rewriting paths by the generator**: the generator does not know in which directory GHC runs, so it does not turn the paths recorded in the generated module into relative paths ([ADR 0046](adr/0046-docs-cli-and-ci-before-v0-1-0.md)).
- **Character encodings that follow the locale**: files are handled only in UTF-8 ([ADR 0045](adr/0045-fixes-before-v0-1-0.md)).
- **Automatic publication to Hackage**, **executables for Windows and for x86-64 macOS** ([ADR 0044](adr/0044-release-v0-1-0.md)).

## Design principles

**Determinism**.
The generator produces byte-for-byte identical output from identical input.
The generated code contains no timestamps and no information about the machine on which the generator ran.
The exception is the paths that the user passes, and they are the same on every machine when they are passed as relative paths.
When the user commits generated files, their differences correspond only to changes of the grammar.

**Wide types, narrow implementation**.
Where future extensions are foreseen (labels of failures, control of memoization), the types are made wide first, and the implementation is limited to the current uses.
When an unimplemented feature is met, the program stops with an error instead of silently ignoring it.

**Purity of the generation core**.
The transformation from a grammar to Haskell source is implemented as pure functions, and the CLI is a thin wrapper around them.
This separation supports both adding a TH front end later and ease of testing.
The language server also makes the processing of messages pure functions, separated from input and output ([ADR 0035](adr/0035-language-server.md)).

**Self-hosting**.
The parser of the `.hpeg` notation is generated from a grammar of the notation written in peg-hs itself ([ADR 0027](adr/0027-switch-to-self-hosted-parser.md)).
The error messages of the notation are made from the labels of that grammar ([ADR 0021](adr/0021-error-recovery.md)).

**Minimal dependencies**.
Dependencies on libraries are limited to those needed.
What is easy to reimplement, such as parsing arguments and formatting output, is reimplemented without relying on external libraries ([ADR 0036](adr/0036-parse-command.md), [ADR 0037](adr/0037-cli-subcommands.md)).

## Module structure

```
packages/
  peg-runtime   -- the runtime library that generated code depends on
                --   input, positions, failures (with labels), memoization, left recursion, recovery, lossless syntax trees
  peg-grammar   -- the parser of the .hpeg notation (self-hosted), grammar AST, static checks, formatting and lint, the grammar interpreter
  peg-codegen   -- pure transformation from grammar AST to Haskell source
  peg-lsp       -- the language server
  peg-cli       -- the command peg-hs (gen, fmt, lint, label, lsp, parse, test, help)
  peg-hooks     -- SetupHooks that generate modules in the build of the user's package
  peg-clib      -- libpeghs, the grammar interpreter as a C library (private)
```

```
examples/
  hooks    -- an example of a user's package that uses peg-hooks. CI builds and runs it
  peghs-c  -- an example of a C program that uses libpeghs. CI builds and runs it
```

```
editors/
  textmate         -- the TextMate grammar
  tree-sitter-hpeg  -- the tree-sitter grammar
  vscode           -- the VS Code extension
  README.md        -- the description of the grammars, put into the release archive
```

Dependencies go one way: `peg-cli → peg-codegen → peg-grammar → peg-runtime`, `peg-cli → peg-lsp → peg-grammar`, and `peg-hooks → peg-codegen`, and peg-runtime depends on no other package.
peg-grammar depends on peg-runtime because it contains the self-hosted parser of the notation (generated by peg-hs itself) ([ADR 0015](adr/0015-implementation-deviations.md)).
Generated code depends only on peg-runtime. The runtime part of syntax trees is in peg-runtime too ([ADR 0019](adr/0019-lossless-syntax-tree.md)).

```
conformance/
  peg-conformance  -- conformance tests with grammars of real languages (private)
```

peg-conformance is placed apart from the published packages and is not published on Hackage.
peg-clib is not published on Hackage either; it is distributed as the built libraries of libpeghs ([ADR 0113](adr/0113-c-library-of-the-grammar-interpreter.md)).

```
wasm/
  peg-wasm  -- functions that take requests for grammar analysis and generation as JSON and return the results as JSON (or CBOR for the format `cbor` of parse), and the wasm reactor that exports them (private)
```

peg-wasm is not published on Hackage either ([ADR 0078](adr/0078-grammar-analysis-in-wasm.md)).

## Conformance tests

In addition to tests of each mechanism, grammars of real languages are written in peg-hs and verified with public test suites.
The four languages have different roles.

- **JSON**: confirms that the generator can process a practical grammar from end to end. All cases must pass, and passing them is the criterion of the completion of the non-left-recursive generator ([ADR 0010](adr/0010-json-conformance.md))
- **CommonMark**: measures the limits of the expressiveness of PEG. The conformance rate and the classification of the causes of failures are recorded as the grounds for considering extensions of the notation ([ADR 0011](adr/0011-commonmark-expressiveness-probe.md)). With the extensions ([ADR 0012](adr/0012-context-sensitive-extensions.md)) and the passing of logical columns ([ADR 0018](adr/0018-tab-partial-consumption.md)), it aims at conformance in all cases
- **Lua 5.5**: verifies left recursion at a practical scale. The indirect left recursion among `prefixexp`, `var`, and `functioncall` and the 12 levels of operator precedence are written as in the syntax of the manual. In addition to accepting all the files of the official test suite, the structure (precedence and associativity) and rejection are checked against answers made from the reference implementation ([ADR 0022](adr/0022-lua-conformance.md), [ADR 0025](adr/0025-lua-toml-implementation-deviations.md))
- **TOML 1.1.0**: verifies the division of work with the checks after the syntax, and recovery from errors. Duplicate keys and redefined tables are rejected in the assembly after the grammar, and the stage of rejection is recorded. All the cases of toml-test check that recovery is total and that the tree is lossless ([ADR 0023](adr/0023-toml-conformance.md), [ADR 0025](adr/0025-lua-toml-implementation-deviations.md))

The snapshots of the conformance rate and the classification of failures of CommonMark, the records and measurements of the rewriting of the Lua grammar, and the tallies of the stages of rejection of TOML are in `docs/conformance/`.

The test data of the four languages is not committed ([ADR 0123](adr/0123-fetch-conformance-data-instead-of-committing.md)).
`conformance/json/`, `conformance/toml/`, `conformance/lua/` and `conformance/commonmark/` each have a `SOURCE`, and `scripts/fetch-conformance.sh` (described in "Six languages with the grammar interpreter") fetches the data into `conformance/data/<language>/`: `test_parsing/` of nst/JSONTestSuite, `tests/` of toml-lang/toml-test v2.2.0, the test suite of Lua 5.5.1 from www.lua.org, and `spec.txt` of commonmark/commonmark-spec 0.31.2.
The tests read the files that `tests/files-toml-1.1.0` lists for TOML, and only the `.lua` files at the top for Lua.
The fuzzing of [ADR 0121](adr/0121-fuzzing-of-grammar-loading-and-the-interpreter.md) uses the inputs of JSON, Lua and TOML as seeds, and fails when one of their directories is not there.
Only the table of character references of WHATWG (`conformance/data/whatwg-entities/`) stays committed; it is not an input of the tests but of `scripts/gen-entities.py`.

### Six languages with the grammar interpreter

The grammars of six more languages are checked with the grammar interpreter, not with a generated parser, on the sources that the official compiler of each language uses in its own tests ([ADR 0114](adr/0114-conformance-of-six-languages-with-the-interpreter.md)).
Each grammar aims at the whole syntax of the latest stable version, except what the ADR of the language leaves out.

| Language | Tests | Grammar | ADR |
| --- | --- | --- | --- |
| Rust | rust-lang/rust 1.100.1 | `conformance/rust/Rust.hpeg` | [ADR 0115](adr/0115-rust-conformance.md) |
| Scala 3 | scala/scala3 3.10.1 | `conformance/scala3/Scala3.hpeg` | [ADR 0116](adr/0116-scala-3-conformance.md) |
| F# | dotnet/fsharp v15.2.405 | `conformance/fsharp/FSharp.hpeg` | [ADR 0117](adr/0117-fsharp-conformance.md) |
| Koka | koka-lang/koka v3.2.9 | `conformance/koka/Koka.hpeg` | [ADR 0118](adr/0118-koka-conformance.md) |
| Idris 2 | idris-lang/Idris2 v0.8.0 | `conformance/idris2/Idris2.hpeg` | [ADR 0119](adr/0119-idris-2-conformance.md) |
| OCaml 5 | ocaml/ocaml 5.5.2 | `conformance/ocaml/OCaml.hpeg` | [ADR 0120](adr/0120-ocaml-5-conformance.md) |

The results are for a demo page that runs the grammars with `peg-hs.wasm` or libpeghs, so these grammars, and the Lua grammar too, use only the predicates that the interpreter evaluates.
`peg-hs parse --interpret` loads each of them, and gives no warning with `--ignore-predicates`.
A predicate is `True`, `False` or a comparison of two terms.
A term is an atom, or the sum or the difference of two atoms, and an atom is a nonnegative decimal integer, `_col`, or the name of a parameter of type `Int`.
Syntax whose delimiters must have the same count, such as the `#`s around a raw string, counts them in parameters of type `Int`.
Syntax whose structure comes from indentation compares `_col` with a parameter of type `Int` that holds the enclosing indentation.
Actions only build the syntax tree and the AST; they do not decide whether an input is accepted.

The directory `conformance/<language>/` holds the grammar and the following files.

- `SOURCE`: where the tests come from, as `key=value` lines: `repository`, `commit`, `sha256` (the SHA-256 of the GitHub archive of the commit), `license`, and optionally `tag` (for the reader), `license-files` and `include`. The `SOURCE` of JSON, TOML, Lua and CommonMark has the same keys, although these languages have no `manifest.tsv`, `golden/` or `cases/`. An archive that is not on GitHub has `url` instead of `repository` and `commit`, with the `sha256` of that archive; `url` with any of `repository`, `commit` and `tree` is an error. The archive of ocaml/ocaml leaves out `testsuite/tests`, so the `SOURCE` of OCaml has `tree-path` and `tree` (the SHA-1 of that tree at the commit) instead of `sha256`.
- `manifest.tsv`: the inputs, one per line, sorted by path: the path from the root of the repository, `accept` or `reject`, the entry rule (`-` for the start rule), and the group of the records.
- `golden/make-manifest.sh`: makes `manifest.tsv` with the reference implementation of the language. An input is `accept` when the reference implementation reports no syntax error, and `reject` when it reports one. Inputs whose result is not decided (an abnormal end, a time-out, or an exclusion of the ADR of the language) are left out, and their numbers are written by reason.
- `cases/`: small inputs for the invariants of the ADR of the language, named `adr<NNNN>_i<number>_<content>[.<entry>].<accept|reject>.<extension>`. A file with the same name and the extension `cst.json` holds the expected CST shape: the `rule` and `error` nodes of the `cst` of `peg-hs parse --interpret --format json` as `{"type", "kind", "children"}`, without tokens, ranges and labels.

The test files are not committed.
`scripts/fetch-conformance.sh [--all] LANGUAGE` downloads the archive that `SOURCE` names (of its commit, or at its `url`) into the cache directory (`PEGHS_CONFORMANCE_CACHE`, by default `$HOME/.cache/peg-hs-conformance`) and compares its SHA-256 with `SOURCE`.
With `tree-path` and `tree`, it fetches only the commit with `git fetch --depth 1` into a bare repository in the cache, and compares the SHA-1 of the tree.
On a mismatch it removes what it fetched, extracts nothing and exits with 1.
Otherwise it extracts into `conformance/data/<language>/`, without the top directory of the archive, the first that applies: with `--all` the whole archive, for running `golden/make-manifest.sh` by hand; with `manifest.tsv` its files and those of `license-files`; with `include` its paths (a directory with all under it, separated by spaces) and the files of `license-files`; otherwise the whole archive.
A path that is not in the archive fails with 1 and leaves `conformance/data/<language>/` as it was.
The archive of a `url` is kept in the cache by the last name of the URL ([ADR 0123](adr/0123-fetch-conformance-data-instead-of-committing.md)).

The reference implementations run only in the workflows `.github/workflows/golden-<language>.yml`, on a push to the branch `golden/<language>` or by hand, and never in the CI of a pull request.
Each workflow installs the reference implementation, fetches the tests of `SOURCE`, runs `golden/make-manifest.sh` twice and compares the two manifests with `cmp`, and uploads the manifest as an artifact, from which it is committed.

`scripts/conformance-languages.sh LANGUAGE LIBPEGHS PEG_HS [--snapshot | --cases]` checks a language with libpeghs.
It exits with 0 when the language has no grammar.
It first parses the inputs of `cases/` with `packages/peg-clib/test/codes.c`, and compares the codes with the names and the CST shapes with the `cst.json` files; `--cases` stops there.
It then parses every input of `manifest.tsv`, and writes, by group and in total, the numbers of `accept` inputs and of those that return 0, of `reject` inputs and of those that return 1, of mismatched inputs, of inputs that return 2 (not UTF-8) and of inputs that return another code.
The mismatched `accept` inputs are counted by the expected symbols of their first syntax error.
The CI job `conformance-languages` runs it with `--snapshot` for each of the six languages.
The job fails when a grammar does not load or has a warning, when a case returns another code or another CST shape, when the fetch fails, when an input returns a code other than 0, 1 and 2, or when, for the first 20 inputs that do not return 2, the code of `codes.c` differs from the exit status of `peg-hs parse --interpret --format json`.
Inputs that do not match their expectation do not fail the job; the numbers are recorded in `docs/conformance/<language>/` when a grammar is added or its numbers change.

## Fuzzing

Grammar loading and the interpreter are fuzzed with generated grammars and inputs ([ADR 0121](adr/0121-fuzzing-of-grammar-loading-and-the-interpreter.md)).
The targets are the stages that `peg-hs parse --interpret`, the wasm reactor and libpeghs share: `interpreted` of `Peg.Lsp.Interpret`, which goes from the text of a grammar to an interpreter, and `interpretValueRecover`, which parses an input with the interpreter.
The test suite `fuzz` of peg-codegen checks three invariants on every case.

- **I1**: for any grammar text of 4096 bytes or less of UTF-8, and for each of `RejectPredicates` and `IgnorePredicates`, `interpreted` ends without an exception, and its errors, when it rejects the grammar, are not empty
- **I2**: for any grammar that I1 loads and any input of 4096 bytes or less of UTF-8, `interpretValueRecover` ends without an exception, with its result evaluated to the JSON that libpeghs writes
- **I3**: for each of the 50 entries of the differential grammars (`Fixture.Differential`, [ADR 0090](adr/0090-grammar-interpreter-without-ghc.md)) and any input of length 64 or less, the interpreter and the generated parser give the same results

Each case runs within 5 seconds and 4,000,000,000 bytes of allocation of its thread.
A case that goes beyond either limit, or throws an exception, fails, and the failure shows the case.

Three generators make the grammar texts in equal parts.

- **Random text**: characters of the notation of grammars, with the line `%module M` first in half of the cases
- **Mutation**: a grammar of the repository (`packages/*/test/fixtures/*.hpeg` and `conformance/**/*.hpeg`) with one to three mutations: the removal of a range, the duplication of a range, the insertion of a range of another grammar, and the replacement of a character
- **Nesting**: a grammar with one nesting of 0 to 300 levels of groups and prefix and postfix operators, across the limit of 256 levels

The inputs of I2 are made of the characters of the literals and the classes of the grammar, with any Unicode character but the surrogates for one in ten.
For a grammar made from the JSON, Lua or TOML grammar of the conformance tests, an input may also be a mutation of a file of the test suite of that language.
The inputs of I3 are strings of `a`, `b` and `c`, with any other character for one in ten.
A text longer than 4096 bytes is cut at a character boundary.

Pull requests and the nightly run differ in the number of cases and the seed.
The job `fuzz` of `ci.yml` runs 2,000 cases of each property from a fixed seed, written in `ci.yml`, so that a pull request runs the same cases as long as the generators, the seeds and the libraries are the same.
`.github/workflows/nightly-fuzz.yml` runs 100,000 cases of each property from a new seed every night at 19:00 UTC on the tip of main.
When it fails, it writes the option that replays the failure (`--quickcheck-replay=...`) and the shrunk case to the summary of the job, and keeps the log as an artifact.
A scheduled run that fails opens an issue, and the next one that passes closes it.

The cases that the fuzzing found are kept in `packages/peg-codegen/test/fuzz/regressions/`.
A case is a grammar `<name>.grammar` and, for I2, an input `<name>.input`, where `<name>` is `adr<NNNN>_<what>` with the number of the ADR that fixed it.
Their extension is not `.hpeg`, so that broken grammars do not fail `peg-hs fmt --check` and `peg-hs lint`.
The suite checks every case of the directory with I1 and I2 before the random cases.
A defect that the fuzzing finds is fixed by an ADR of its own, which adds its case to the directory.

## Order of development

The order of the first stages is peg-runtime → peg-grammar → peg-codegen (without left recursion) → the JSON conformance tests → benchmarks → support of left recursion → the measurement of the expressiveness with CommonMark → the context-sensitive extensions and the measurement again → self-hosting.
This order and the correspondence between the stages and the ADRs are defined in [ADR 0013](adr/0013-roadmap-toolchain-memo.md).
After that, the specification of language extensions ([ADR 0016](adr/0016-language-extensions.md)), the choice of memoization ([ADR 0017](adr/0017-nomemo-implementation.md)), the partial consumption of tabs ([ADR 0018](adr/0018-tab-partial-consumption.md)), and the lossless syntax tree ([ADR 0019](adr/0019-lossless-syntax-tree.md)) were implemented.
After recovery from errors ([ADR 0021](adr/0021-error-recovery.md)), the conformance tests of Lua ([ADR 0022](adr/0022-lua-conformance.md)) and TOML ([ADR 0023](adr/0023-toml-conformance.md)) were done. The two are independent of each other. Before Lua, the fix of the number of evaluations of nested left recursion ([ADR 0024](adr/0024-discard-seed-dependents-only.md)) was done.
The switch to the self-hosted parser was made after confirming that it returns the same results as the handwritten parser and after it passed all the checks, including conformance in all cases of CommonMark ([ADR 0015](adr/0015-implementation-deviations.md), [ADR 0027](adr/0027-switch-to-self-hosted-parser.md)).
After that, unit values ([ADR 0030](adr/0030-unit-values-are-not-counted.md)), rule templates ([ADR 0031](adr/0031-rule-templates.md)), the split into subcommands ([ADR 0037](adr/0037-cli-subcommands.md)), formatting ([ADR 0032](adr/0032-grammar-formatter.md)), lint ([ADR 0033](adr/0033-grammar-linter.md)), syntax highlighting ([ADR 0034](adr/0034-syntax-highlighting.md)), the language server ([ADR 0035](adr/0035-language-server.md)), and the parse display ([ADR 0036](adr/0036-parse-command.md)) were implemented in this order.
The first release, `v0.1.0-rc1`, was tagged after implementing the range and procedure of releases ([ADR 0044](adr/0044-release-v0-1-0.md)), the fixes of usability and portability ([ADR 0045](adr/0045-fixes-before-v0-1-0.md)), and the fixes of the details of the documents and the CLI ([ADR 0046](adr/0046-docs-cli-and-ci-before-v0-1-0.md)).
The sequence numbers of the ADRs are the order of the decisions, not the order of the implementation.

Left recursion comes later because, when a non-left-recursive packrat parser already works, adding the growth loop can be localized as "a change of the initial values and the update rule of the memo table".
If left recursion were built in from the beginning, it would be impossible to tell whether a bug is in the basic mechanism or in the growth loop.

## Open questions

The following are kept as remaining issues and are not settled in this document.

- Inserting labels at positions covered by recovery rules. It needs a change of the runtime semantics so that a thrown label without a recovery rule is caught by the recovery of an outer label ([ADR 0054](adr/0054-automatic-label-insertion.md))
- Forms that the check of label safety cannot prove. The Golem grammar puts `%safe` on 14 labels for the following reasons. All of them are false positives because the approximation of the check is coarse ([ADR 0029](adr/0029-label-safety-implementation-deviations.md), [ADR 0038](adr/0038-label-check-precision-and-strip-labels-entries.md))
  - It does not compare the values of arguments of rules. It cannot tell the difference in the number of characters that `Ind(ind)` and `Ind(ind + 2)` read
  - It uses a fixed leading literal only for comparison with the following alternatives, not after a repetition
  - It cannot compare two loops
  - It does not look inside a matched rule. It cannot tell that a matched line begins with a particular character
  - It does not know the values of semantic predicates (such as `r == h`). The declaration of the range of characters that a semantic predicate decides also remains, as [ADR 0038](adr/0038-label-check-precision-and-strip-labels-entries.md) left it for later
- Building the vsix of the VS Code extension and publishing it on the Marketplace ([ADR 0044](adr/0044-release-v0-1-0.md)). It is now installed from `editors/` of the repository
- An example for Helix of installing the tree-sitter grammar from git without cloning (`git`, `rev`, and `subpath` of `source` of `[[grammar]]`). It has not been checked, so it is not in the README ([ADR 0074](adr/0074-neovim-tree-sitter-from-github.md))

## References

- Ford, B. 2004. Parsing Expression Grammars: A Recognition-Based Syntactic Foundation. POPL 2004.
- Medeiros, S., Mascarenhas, F., Ierusalimschy, R. 2014. Left Recursion in Parsing Expression Grammars. Science of Computer Programming 96.
- Warth, A., Douglass, J., Millstein, T. 2008. Packrat Parsers Can Support Left Recursion. PEPM 2008. (For comparison; not adopted.)
- Maidl, A. M., Mascarenhas, F., Medeiros, S., Ierusalimschy, R. 2016. Error Reporting in Parsing Expression Grammars. Science of Computer Programming 132.
