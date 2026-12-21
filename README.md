# peg-hs

peg-hs is a toolchain that generates Haskell parsers from grammars written as PEGs (Parsing Expression Grammars).

[日本語の README](README.ja.md)

## Overview

A grammar is written in a `.hpeg` file.
Each rule has a result type and semantic actions: Haskell expressions that make the value of the rule when it succeeds.
`peg-hs gen` generates a Haskell module from the grammar, and a program calls the `parse` of that module to get its own AST directly.

Compared with other parser generators, peg-hs has these features:

- **Left recursion as written**: direct and indirect left recursion, such as `Expr <- Expr '+' Term / Term`, is accepted. The semantics is bounded left recursion (Medeiros et al. 2014) ([ADR 0001](docs/adr/0001-bounded-left-recursion.md)).
- **Small dependencies of generated modules**: a generated module depends only on the runtime library peg-runtime. The same grammar generates the same module byte for byte, so generated modules can be committed ([ADR 0002](docs/adr/0002-standalone-code-generator.md)).
- **Type errors at the lines of the grammar**: GHC reports type errors in actions at the line and column of the `.hpeg` file ([ADR 0014](docs/adr/0014-generated-module-api.md)).
- **Context-sensitive syntax**: semantic predicates, parameterized rules, a read-only parse environment and column references express indentation-sensitive syntax and forward references, while keeping packrat memoization and left recursion correct ([ADR 0012](docs/adr/0012-context-sensitive-extensions.md)).
- **Syntax trees that keep whitespace and comments**: with `%syntax`, a lossless syntax tree in the style of rust-analyzer is built too, for tools such as formatters and linters ([ADR 0019](docs/adr/0019-lossless-syntax-tree.md)).
- **Recovery from syntax errors**: labelled failures (`e ^label` and `%recover`) report several errors in one parse. The recovering mode always returns a lossless syntax tree with error nodes, for language servers ([ADR 0021](docs/adr/0021-error-recovery.md)).

Grammars of real languages check the conformance:

- **JSON** ([JSONTestSuite](https://github.com/nst/JSONTestSuite)): all 95 must-accept and all 188 must-reject cases pass.
- **CommonMark 0.31.2**: all 652 examples of the specification conform.
- **Lua 5.5** (the official test suite of Lua 5.5.1): a grammar that keeps the manual's syntax with its indirect left recursion accepts all 34 files. Precedence, associativity and rejection agree with expectations made from the reference implementation.
- **TOML 1.1.0** ([toml-test](https://github.com/toml-lang/toml-test) v2.2.0): all 214 valid cases match the expected JSON, and all 467 invalid cases are rejected. The recovering mode returns a lossless syntax tree for every case.
- **Rust, Scala 3, F#, Koka, Idris 2 and OCaml 5** (the sources of the tests of each official compiler): the grammars run on the grammar interpreter, with only the predicates that it evaluates, so that libpeghs and `peg-hs.wasm` give the same results as the CLI. The reference compiler of each language decides which inputs must be accepted and which rejected; the numbers are recorded in `docs/conformance/` ([ADR 0114](docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md)).

**Status**: release candidates (the latest is v0.1.0-rc9) are distributed on GitHub [Releases](https://github.com/tett23/peg-hs/releases).
It is not on Hackage yet ([ADR 0044](docs/adr/0044-release-v0-1-0.md)).

## Installation

### Executables

GitHub [Releases](https://github.com/tett23/peg-hs/releases) has `peg-hs` for Linux (x86-64) and macOS (arm64).
Extract the archive and put `peg-hs` in a directory on `PATH`.
`SHA256SUMS` of the same release checks that the archive is intact.
The archive also has the editor grammars in `editors/` ([Editors](#editors)).

```sh
tar xzf peg-hs-0.1.0-rc9-x86_64-linux.tar.gz
install peg-hs-0.1.0-rc9-x86_64-linux/peg-hs ~/.local/bin/
peg-hs --version
```

### From source

On other platforms, build from source.
It needs GHC 9.10, 9.12 or 9.14, and cabal-install ([ADR 0045](docs/adr/0045-fixes-before-v0-1-0.md)).

```sh
git clone https://github.com/tett23/peg-hs.git
cd peg-hs
cabal install exe:peg-hs --installdir="$HOME/.local/bin" --install-method=copy --overwrite-policy=always
```

The typed parser and the syntax-tree parser used by peg-hs come from
[`Peg.hpeg`](packages/peg-grammar/grammar/Peg.hpeg) and
[`PegSyntax.hpeg`](packages/peg-grammar/grammar/PegSyntax.hpeg).
Both import their shared rules from
[`PegRules.hpeg`](packages/peg-grammar/grammar/PegRules.hpeg).

## A first grammar

This section generates and uses a grammar of expressions with addition, multiplication and parentheses.
Put the following grammar in `grammar/Calc.hpeg`.

<!-- readme-example: grammar/Calc.hpeg -->
```hpeg
%module Calc.Parser
%{
import qualified Data.Text as T

data Expr = Num Int | Add Expr Expr | Mul Expr Expr
  deriving (Show)
}%

# Addition binds looser than multiplication, and both associate to the left,
# as written with left recursion.
Expr :: Expr
Expr <- l:Expr '+' Sp r:Term { Add l r }
     / Term

Term :: Expr
Term <- l:Term '*' Sp r:Atom { Mul l r }
     / Atom

Atom :: Expr
Atom <- d:$[0-9]+ Sp { Num (read (T.unpack d)) }
     / '(' Sp Expr ')' Sp

Sp <- ' '*
```

`%module` is the name of the generated module.
Between `%{` and `}%` (a verbatim block) is Haskell that goes into the generated module as it is.
`Expr :: Expr` is the result type of the rule `Expr`, and `Expr <- ...` defines the rule.
A rule without a type annotation and without values, such as `Sp`, has type `()`; rules with parameters and templates need one ([ADR 0066](docs/adr/0066-omit-unit-type-annotations.md)).
`l:Expr` names a result (a binding), and `{ Add l r }` is an action.
Rule parameters and bindings cannot use Haskell reserved words such as `case`. The check follows `%language` for extension keywords such as `mdo` under `RecursiveDo`. A parameter named `_` remains a wildcard; its memoization key uses `()` for that component ([ADR 0097](docs/adr/0097-verify-hpeg-and-generated-haskell-in-lean.md)).

Use `%nomemo-repeat Rule 1` to disable memoization for a selected repetition by its number within a rule ([ADR 0129](docs/adr/0129-selectively-disable-repetition-memoisation.md)).
`$[0-9]+` takes the text it read (a `Text`) as its value.
[docs/syntax.en.md](docs/syntax.en.md) explains the notation in detail.

Generate the module with `peg-hs gen`.

```sh
peg-hs gen grammar/Calc.hpeg -o src/Calc/Parser.hs
```

A generated module records the paths given to `gen`: in the comment at its top, and in `LINE` pragmas that point the errors of GHC at the lines of the grammar.
Give paths relative to the directory of the package that compiles the module.
cabal runs GHC in that directory, so editors can open the grammar from the location of an error, and the module is the same on every machine ([ADR 0046](docs/adr/0046-docs-cli-and-ci-before-v0-1-0.md)).

To try the grammar before putting the module in a project, `peg-hs parse` parses an input with it.

```sh
echo -n '1 + 2 * (3 + 4)' > input.txt
peg-hs parse grammar/Calc.hpeg input.txt
```

```text
Add (Num 1) (Mul (Num 2) (Add (Num 3) (Num 4)))
```

### Three styles: generated types, a syntax tree, or typed values

A grammar is written in one of three styles, and a grammar without `%syntax` can mix the first and the third rule by rule.
The grammar above returns typed values: its rules have type annotations and actions.

Without type annotations and actions, peg-hs decides the types of the values from the grammar ([ADR 0075](docs/adr/0075-generated-types-for-rules-without-actions.md)).

```hpeg
%module Calc.Generated

Expr <- Expr '+' Sp Term @Add
     / Term

Term <- Term '*' Sp Atom @Mul
     / Atom

Atom <- Num
     / '(' Sp Expr ')' Sp

Num <- $[0-9]+ Sp

Sp <- ' '*
```

A rule whose alternatives have no value but `()`, such as `Sp`, has type `()`.
A rule whose alternatives have one value each, all of one type, has that type: `Num` returns the `Text` of `$[0-9]+`.
Any other rule gets a type generated for it, with a constructor for each alternative and `deriving (Eq, Show)`, which `%deriving` changes: `Expr` and `Term` have alternatives with two values and one, and the values of `Atom` are a `Text` and an `Expr`.
`@Add` names the constructor of an alternative; without it, the names are the type name and the number of the alternative (`Expr2`).
The module declares and exports these types:

```haskell
data Expr = Add Expr Term | Expr2 Term
  deriving (Eq, Show)

data Term = Mul Term Atom | Term2 Atom
  deriving (Eq, Show)

data Atom = Atom1 Text | Atom2 Expr
  deriving (Eq, Show)
```

The second style writes `%syntax` and neither type annotations nor actions, and reads the results from the lossless syntax tree that `parseSyntax` returns ([ADR 0068](docs/adr/0068-untyped-rules-in-syntax-grammars.md)).

```hpeg
%module Calc.Syntax
%syntax
%token Num

Expr <- Expr '+' Sp Term
     / Term

Term <- Term '*' Sp Atom
     / Atom

Atom <- Num Sp
     / '(' Sp Expr ')' Sp

Num <- $[0-9]+

Sp <- ' '*
```

In a grammar with `%syntax`, an alternative without an action of a rule without a type annotation has the value `()`, whatever the values of its elements, such as the capture `$[0-9]+`.
Write type annotations and actions only where typed values are needed.

The styles differ in cost.
On a JSON document of 800,000 characters, compared with the typed grammar without `%syntax`, the style with generated types took about 0.97 times the time and 1.18 times the peak live memory, without converting the generated values to other types ([docs/benchmarks/2026-11-06-json-generated-types.md](docs/benchmarks/2026-11-06-json-generated-types.md)); the style with the syntax tree took about 1.2 times the time and 1.2 times the memory in the same measurement ([docs/benchmarks/2026-11-06-json-generated-types.md](docs/benchmarks/2026-11-06-json-generated-types.md); an earlier measurement gave 1.6 and 1.1 times, [docs/benchmarks/2026-11-06-json-untyped-syntax.md](docs/benchmarks/2026-11-06-json-untyped-syntax.md)).
When speed matters, write type annotations and actions, and leave out `%syntax`; in a grammar without `%syntax`, this can be done for the rules that take the time only.

## Using a generated module

A generated module exports the entry point of the start rule, `parse :: Text -> Either ParseError a`.
`a` is the type of the start rule: the first rule, or the one that `%start` names.
When parsing fails, `ParseError` has the farthest position that was read and the set of tokens expected there.
`renderParseError` of `Peg.Runtime` turns it into a line such as `1:4: expected ' ', '(' or [0-9]`.
A grammar can give a rule a display name with `%expect`, and a label a message with `%message` ([docs/syntax.en.md](docs/syntax.en.md#display-names-of-rules-and-messages-of-labels)).
A failure at the start of a rule with a display name lists the name instead of the terminals of the rule (`1:3: expected expression`), and a failure with a label with a message is shown as the message (`1:5: missing ')'`), which is also in `parseErrorMessage`.
The recovering entry points of a grammar with labels return `SyntaxError`s, which `renderSyntaxError` turns into lines of the same form.

This program parses a line of standard input and shows the AST or the error.

<!-- readme-example: src/Main.hs -->
```haskell
module Main (main) where

import Calc.Parser (parse)
import qualified Data.Text.IO as TIO
import Peg.Runtime (renderParseError)

main :: IO ()
main = do
  input <- TIO.getLine
  case parse input of
    Right expr -> print expr
    Left err -> TIO.putStrLn (renderParseError err)
```

The `.cabal` file of the package adds peg-runtime and text to `build-depends`.
The comment at the top of a generated module names the versions of peg-runtime it needs (`-- It needs peg-runtime >=0.1 && <0.2.`).

```cabal
executable calc
  main-is:          Main.hs
  hs-source-dirs:   src
  other-modules:    Calc.Parser
  build-depends:
    , base
    , peg-runtime  >=0.1 && <0.2
    , text
  default-language: GHC2021
```

peg-runtime is not on Hackage yet.
Until it is, point `cabal.project` at the GitHub repository, with the tag of the release of peg-hs to use.

```cabal
packages: .

source-repository-package
  type:     git
  location: https://github.com/tett23/peg-hs
  tag:      v0.1.0-rc9
  subdir:   packages/peg-runtime
```

After changing the grammar, generate the module again with `peg-hs gen` and commit it too.
Since the module follows from the grammar, generating it again in CI and checking that nothing changed catches a forgotten generation.

A generated module also exports:

- the entry points of the rules that `%entry` names (such as `parseExpr`);
- with `%syntax`, `parseSyntax`, which returns the lossless syntax tree ([ADR 0019](docs/adr/0019-lossless-syntax-tree.md));
- with `%recover`, `parseRecover`, which recovers from errors and returns all of them, and, with `%syntax` too, `parseSyntaxRecover`, which returns the syntax tree with error nodes ([ADR 0021](docs/adr/0021-error-recovery.md));
- with `%env`, every entry point takes the value of the parse environment as its first argument ([ADR 0012](docs/adr/0012-context-sensitive-extensions.md)).

Use `Peg.Runtime.Syntax.syntaxGreen` when a syntax tree traversal needs only kinds, child labels, and token text.
It returns the node's green tree in constant time, so the traversal can skip building views with positions and parents. [ADR 0134](docs/adr/0134-expose-the-green-syntax-tree.md)

The Haddock of `Peg.Codegen` (peg-codegen) and `Peg.Runtime` (peg-runtime) has the full list.

The entry points take `Text`.
To parse a file, read its bytes and turn them into `Text` with `decodeInput` of `Peg.Runtime` ([ADR 0093](docs/adr/0093-utf8-bytestring-input.md)).
`decodeInput` removes a byte order mark at the start, and returns the position of the first bytes that are not UTF-8 as a `Utf8Error`.
`renderUtf8Error` turns it into a line such as `2:2: invalid UTF-8`.
Unlike `Data.Text.IO`, it does not depend on the encoding of the locale.

```haskell
import Calc.Parser (parse)
import qualified Data.ByteString as BS
import qualified Data.Text.IO as TIO
import Peg.Runtime (decodeInput, renderParseError, renderUtf8Error)

parseFile :: FilePath -> IO ()
parseFile path = do
  bytes <- BS.readFile path
  case decodeInput bytes of
    Left err -> TIO.putStrLn (renderUtf8Error err)
    Right input -> case parse input of
      Right expr -> print expr
      Left err -> TIO.putStrLn (renderParseError err)
```

This needs bytestring in `build-depends` too.
`gen --export` narrows the entry points and the names of `%syntax` to those a program uses ([ADR 0061](docs/adr/0061-select-generated-exports.md)).

## Sharing rules between grammars

A grammar can import the rules of a **library**, a `.hpeg` file with `%library` and only comments and rules ([ADR 0092](docs/adr/0092-import-rules-from-other-grammars.md)):

```hpeg
# grammar/lex/Ident.hpeg
%library

Ident :: Text
Ident <- $[a-zA-Z_]+ Sp

Sp <- [ \t]*
```

```hpeg
# grammar/Calc.hpeg
%module Calc.Parser
%import lex/Ident.hpeg

%{
import Data.Text (Text)
}%

Assign :: (Text, Text)
Assign <- n:Ident '=' Sp v:Ident { (n, v) }
```

The path of `%import` is relative to the directory of the grammar, without `..`, and no part of it may be a symbolic link.
The rules of the grammar and of its libraries make one set of names, and a rule of a library calls only the rules of its library.
The grammar alone decides about the generated module: a library has no directives other than `%library` and no verbatim blocks, and its Haskell is resolved in the module of the grammar.
Imports are one level deep: a library cannot import.
`gen`, `parse`, `test`, `lint`, `label`, the language server, peg-hooks and the WebAssembly read the libraries; errors in a library are reported at the library, in the form `grammar/lex/Ident.hpeg:LINE:COLUMN: error: ...`.
Diagnostics include the file name for any position in the message that refers to another file.
[docs/syntax.en.md](docs/syntax.en.md#importing-the-rules-of-other-files) has the rules.

## Generating the module in the build

Instead of generating the module with `peg-hs gen` and committing it, a cabal package can generate it in its own build, with the package peg-hooks ([ADR 0085](docs/adr/0085-generate-modules-in-the-build-with-setup-hooks.md)).
The build then needs no `peg-hs` executable.
The two ways differ in what the repository has:

- **Committing the module**: the repository has the generated module, and its diff can be reviewed. Any build tool can build the package, and `peg-hs` is needed only to generate the module again.
- **Generating in the build**: the repository has the grammar only, and the build generates the module again when the grammar changes. It needs `build-type: Hooks` of Cabal 3.14 or later.

The `.cabal` file of the package sets `build-type: Hooks`, and names peg-hooks in `custom-setup`.
The generated module goes in `autogen-modules`, as well as in `other-modules` or `exposed-modules`.

```cabal
cabal-version:      3.14
name:               calc
version:            0.1.0.0
build-type:         Hooks
extra-source-files: grammar/Calc.hpeg

custom-setup
  setup-depends:
    , base
    , Cabal-hooks  >=3.14 && <3.17
    , peg-hooks    >=0.1  && <0.2

executable calc
  main-is:          Main.hs
  hs-source-dirs:   src
  other-modules:    Calc.Parser
  autogen-modules:  Calc.Parser
  build-depends:
    , base
    , peg-runtime  >=0.1 && <0.2
    , text
  default-language: GHC2021
```

`SetupHooks.hs`, next to the `.cabal` file, gives each grammar with the name of its module.
The name must be the one of `%module` in the grammar; otherwise the build stops with an error at `%module`.
To use other hooks too, join them with `<>`.

```haskell
module SetupHooks (setupHooks) where

import Distribution.Simple.SetupHooks (SetupHooks)
import Peg.Hooks (Grammar (..), pegSetupHooks)

setupHooks :: SetupHooks
setupHooks = pegSetupHooks [Grammar "grammar/Calc.hpeg" "Calc.Parser"]
```

cabal builds a setup script of its own for `build-type: Hooks`, but `cabal check` wants a `Setup.hs`.
Put the same one as cabal's.

```haskell
module Main (main) where

import Distribution.Simple (defaultMainWithSetupHooks)
import SetupHooks (setupHooks)

main :: IO ()
main = defaultMainWithSetupHooks setupHooks
```

`cabal.project` points at peg-hooks and the packages it depends on, peg-codegen and peg-grammar, as well as peg-runtime.
peg-hooks is in v0.1.0-rc7 and later releases.

```cabal
packages: .

source-repository-package
  type:     git
  location: https://github.com/tett23/peg-hs
  tag:      v0.1.0-rc9
  subdir:   packages/peg-runtime packages/peg-grammar packages/peg-codegen packages/peg-hooks
```

Before each component is built, a rule of peg-hooks reads the grammar, checks it as `peg-hs gen` does, and writes the module to the autogen directory of the component.
An error in the grammar stops the build, as `grammar/Calc.hpeg:20:28: error: ...`, and GHC reports a type error of an action at the line of the grammar.
The warnings about labels are shown and do not stop the build; there are no options such as `--Werror` or `--export`.

The grammar, and the libraries it imports, must be in `extra-source-files`.
cabal does not see a change of a file that is not listed there, and keeps building the old module.
The first build takes some minutes more: GHC 9.10 comes with Cabal 3.12, so cabal builds Cabal for the setup script.
[examples/hooks](examples/hooks) is a package that generates its parser in this way, and CI builds it.

## Using a grammar from C and Rust

`peg-hs ffi` writes the Haskell sources of a C library of a grammar, so that a program in C or Rust can parse with the grammar by a function call, without starting a process ([ADR 0111](docs/adr/0111-c-library-of-a-grammar-for-ffi.md)).
The library returns the bytes that `peg-hs parse --format cbor` writes: the CST, the AST and the syntax errors as one CBOR data item.
The grammar is fixed when the library is built; the library does not read the grammar when it runs.

```sh
peg-hs ffi --prefix calc grammar/Calc.hpeg -o calc-ffi
```

The command checks and generates the grammar as `peg-hs gen` does, and writes these files to the directory; it does not run `ghc`:

- `calc-ffi/src/Calc/Parser.hs` (the path of `%module`) and `calc-ffi/src/PegHsFfi/Ast.hs`: the modules that `peg-hs parse` compiles for `--format cbor`. `PegHsFfi/Ast.hs` is written only when the AST comes from the grammar, that is, without `%syntax` and when the start rule has no type annotation and no action.
- `calc-ffi/src/PegHsFfi/Export.hs`: the C entry points, as `foreign export`s.
- `calc-ffi/src/Peg/Runtime.hs` and the files under `calc-ffi/src/Peg/Runtime/`: the sources of peg-runtime.
- `calc-ffi/calc.h`: the C header. It does not include `HsFFI.h`, so a C program needs no include directory of GHC.

The directory is created if missing; its files are overwritten, and other files are kept.
On an error, the directory is not created and nothing is written.
`--prefix` names the C functions and the header, and takes a name of `[a-z_][a-z0-9_]*`.
Without it, the prefix is the name of `%module` in lower case with `_` for `.`, such as `calc_parser` for `Calc.Parser`; when that is not such a name, give `--prefix`.
A grammar with `%env` is not supported, and the `%module` of the grammar must not be `PegHsFfi`, `Peg.Runtime` or a name under them.
Do not name modules of your own that the grammar imports with names that start with `PegHsFfi` either: `peg-hs ffi` does not check them.

The header declares two functions besides `hs_init` and `hs_exit` of the GHC runtime.
`calc_parse_cbor(input, len, &out, &out_len, &error_offset)` parses `len` bytes with the start rule, and returns one of four values:

| Value | Meaning |
|---|---|
| 0 | `*out` is the CBOR of `*out_len` bytes, the same as `peg-hs parse --format cbor` writes; free it with `calc_free`. Syntax errors return 0 too, in the member `errors` of the CBOR. |
| 1 | The input is not UTF-8; `*error_offset` is the byte offset of the first invalid byte. |
| 2 | An invalid argument: `input` is NULL with `len` greater than 0, or `out`, `out_len` or `error_offset` is NULL. |
| 3 | The parse raised a Haskell exception. |

`*out` is NULL and `*out_len` is 0 unless the value is 0.
`input` is copied, and can be freed after the call.
`*error_offset` counts from 0 after a byte order mark at the start; the position of `peg-hs parse` in the error of an input that is not UTF-8 counts from 1, with the byte order mark.
`calc_free(NULL)` does nothing.

Call `hs_init(NULL, NULL)` once before the first call and `hs_exit()` once after the last, and call the library from one thread.
The library is for 64-bit systems, and one process links the library of one grammar only: two libraries both have the GHC runtime, peg-runtime and the modules `PegHsFfi`, and their symbols collide.

Build a static library with GHC 9.10.
When the Haskell of the grammar imports modules or packages of your own, add their `-i` options and packages to the command.

```sh
ghc-9.10.3 -staticlib -O1 -icalc-ffi/src -outputdir calc-ffi/build -o libcalc.a calc-ffi/src/PegHsFfi/Export.hs
```

A Rust crate builds and links the library in its `build.rs`.
The static library has the GHC runtime, but the program links the libraries that the runtime needs: `iconv` and `ffi` on macOS, and `gmp`, `m`, `rt`, `dl` and `pthread` on Linux.
On Linux, the code of GHC is not position independent, so the executable is linked with `-no-pie`.

```rust
// build.rs
use std::{env, path::PathBuf, process::Command};

fn main() {
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let lib = out.join("calc-ffi");
    let ok = Command::new("peg-hs")
        .args(["ffi", "--prefix", "calc", "grammar/Calc.hpeg", "-o"]).arg(&lib)
        .status().unwrap().success()
        && Command::new("ghc-9.10.3")
            .args(["-staticlib", "-O1"])
            .arg(format!("-i{}", lib.join("src").display()))
            .arg("-outputdir").arg(out.join("build"))
            .arg("-o").arg(out.join("libcalc.a"))
            .arg(lib.join("src/PegHsFfi/Export.hs"))
            .status().unwrap().success();
    assert!(ok, "building the library of the grammar failed");
    println!("cargo:rerun-if-changed=grammar/Calc.hpeg");
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=calc");
    let libraries: &[&str] = match env::var("CARGO_CFG_TARGET_OS").unwrap().as_str() {
        "macos" => &["iconv", "ffi"],
        _ => {
            println!("cargo:rustc-link-arg=-no-pie");
            &["gmp", "m", "rt", "dl", "pthread"]
        }
    };
    for l in libraries {
        println!("cargo:rustc-link-lib=dylib={l}");
    }
}
```

The Rust program declares the functions of the header in an `extern "C"` block, and reads the CBOR with a crate of its choice.
[examples/ffi-rust](examples/ffi-rust) is such a crate; its `build.rs` also takes `peg-hs` from the variable `PEG_HS` and `ghc` from `GHC`, and its `test.sh` checks that it writes the same CBOR as `peg-hs parse --format cbor`:

```sh
PEG_HS=$(cabal list-bin exe:peg-hs) examples/ffi-rust/test.sh
```

When the grammar changes so that `PegHsFfi/Ast.hs` is no longer written, the file of a previous run stays in the directory.
A build that compiles every file under `src` needs it removed by hand; the command above compiles only the modules that `Export.hs` imports.

The AST is that of `peg-hs parse --format json`: the values of the rules without type annotations and actions, and `null` for the values that only Haskell computes.

## Using the grammar interpreter from other languages

libpeghs is the grammar interpreter as a C library, for programs in any language that calls C functions ([ADR 0113](docs/adr/0113-c-library-of-the-grammar-interpreter.md)).
A program passes the source of a `.hpeg` grammar at run time, and gets for each input the CST, the AST and the syntax errors as the JSON or CBOR of `peg-hs parse --interpret --ignore-predicates --format json` or `cbor`.
The grammar can change without rebuilding the program, one process can load any number of grammars, and threads can parse with a grammar at once.
The program needs no GHC; the archive includes the GHC runtime, which the library starts at the first call.

The GitHub Releases have `libpeghs-<version>-x86_64-linux.tar.gz` and `libpeghs-<version>-aarch64-macos.tar.gz`, with the header `include/peghs.h`, the static library `lib/libpeghs.a`, the dynamic library and the libraries it loads in `lib/shared/`, and a `README.md` on linking.
From a checkout, `scripts/build-peghs.sh DIR` builds the same directory.

```c
int peghs_grammar_load(const uint8_t *request, size_t len, peghs_grammar **grammar,
                       uint8_t **diagnostics, size_t *diagnostics_len);
void peghs_grammar_free(peghs_grammar *grammar);
int peghs_parse(const peghs_grammar *grammar, const uint8_t *input, size_t len,
                int format, uint8_t **out, size_t *out_len); /* PEGHS_JSON, PEGHS_CBOR, PEGHS_JSON_CST or PEGHS_CBOR_CST */
void peghs_free(uint8_t *bytes);
const char *peghs_version(void);
```

- `peghs_grammar_load` takes a request in the form of the `parse` request of `peg-hs.wasm` ([WebAssembly](#webassembly)): `{"grammar": "...", "entry": null, "imports": {}}`. It returns 0 with the grammar and a JSON array of warnings, 1 with a JSON array of errors, and 2 with `{"error": "..."}` for a request that is not such an object.
- Semantic predicates that the interpreter cannot evaluate are Haskell, and are ignored: they succeed, and each gives the warning `the predicate &{ e } is ignored`. A grammar that relies on them, such as one that tells keywords from names with a predicate, may then accept more inputs or reject valid ones.
- `peghs_parse` returns 0 without syntax errors, 1 with them, and 2 for an input that is not UTF-8, with `{"error":"invalid UTF-8","offset":o,"line":l,"column":c}` in the format asked.
- Both return -1 for an invalid argument and -2 for a Haskell exception, and write nothing then. Free each output with `peghs_free`, and each grammar with `peghs_grammar_free`.
- Do not use the library in a program built with GHC, or with another library that contains the GHC runtime, such as one of `peg-hs ffi`. Haskell programs use `Peg.Grammar.Interpret` of peg-grammar.

### C

[examples/peghs-c](examples/peghs-c) loads a grammar file and prints the JSON of an input, and CI links it with both libraries on Linux and macOS:

```sh
# The static library. On Linux, the code of GHC is not position independent.
cc -I libpeghs/include main.c -no-pie libpeghs/lib/libpeghs.a -lgmp -lffi -lm -lrt -ldl -lpthread   # Linux
cc -I libpeghs/include main.c libpeghs/lib/libpeghs.a -liconv -lffi                                # macOS
# The dynamic library: keep lib/shared/ as a whole, the libraries find each other there.
cc -I libpeghs/include main.c -L libpeghs/lib/shared -lpeghs -Wl,-rpath,"$PWD/libpeghs/lib/shared"
```

On Linux, `libgmp` and `libffi` come from the system.

### Rust (unchecked)

Declare the functions and link the dynamic library in `build.rs`:

```rust
// build.rs
fn main() {
    let dir = "/opt/libpeghs/lib/shared";
    println!("cargo:rustc-link-search=native={dir}");
    println!("cargo:rustc-link-lib=dylib=peghs");
    println!("cargo:rustc-link-arg=-Wl,-rpath,{dir}");
}
```

```rust
use std::os::raw::c_int;

const PEGHS_JSON: c_int = 0;

#[repr(C)]
pub struct PeghsGrammar {
    _private: [u8; 0],
}

extern "C" {
    fn peghs_grammar_load(request: *const u8, len: usize, grammar: *mut *mut PeghsGrammar,
                          diagnostics: *mut *mut u8, diagnostics_len: *mut usize) -> c_int;
    fn peghs_parse(grammar: *const PeghsGrammar, input: *const u8, len: usize, format: c_int,
                   out: *mut *mut u8, out_len: *mut usize) -> c_int;
    fn peghs_free(bytes: *mut u8);
    fn peghs_grammar_free(grammar: *mut PeghsGrammar);
}

/// The code and the JSON of an input; the grammar comes from peghs_grammar_load.
unsafe fn parse_json(grammar: *const PeghsGrammar, input: &[u8]) -> (c_int, Vec<u8>) {
    let (mut out, mut len) = (std::ptr::null_mut(), 0);
    let code = peghs_parse(grammar, input.as_ptr(), input.len(), PEGHS_JSON, &mut out, &mut len);
    let bytes = if out.is_null() { Vec::new() } else { std::slice::from_raw_parts(out, len).to_vec() };
    peghs_free(out);
    (code, bytes)
}
```

[examples/ffi-rust](examples/ffi-rust) links a library of `peg-hs ffi` in the same way; one process cannot have both.

### JVM (unchecked)

From Java 22, the Foreign Function and Memory API calls the dynamic library; Scala and Kotlin use the same API. The statements below are an excerpt from a method that may throw.

```java
import java.lang.foreign.*;
import java.lang.invoke.MethodHandle;
import java.nio.file.Path;
import static java.lang.foreign.ValueLayout.*;

var linker = Linker.nativeLinker();
// libpeghs.dylib on macOS.
var lib = SymbolLookup.libraryLookup(Path.of("/opt/libpeghs/lib/shared/libpeghs.so"), Arena.global());
MethodHandle load = linker.downcallHandle(lib.find("peghs_grammar_load").orElseThrow(),
    FunctionDescriptor.of(JAVA_INT, ADDRESS, JAVA_LONG, ADDRESS, ADDRESS, ADDRESS));
MethodHandle free = linker.downcallHandle(lib.find("peghs_free").orElseThrow(),
    FunctionDescriptor.ofVoid(ADDRESS));

try (var arena = Arena.ofConfined()) {
    byte[] request = "{\"grammar\":\"%module M\\nS <- 'a'\\n\"}".getBytes("UTF-8");
    var req = arena.allocate(request.length);
    req.copyFrom(MemorySegment.ofArray(request));
    var grammar = arena.allocate(ADDRESS);
    var diagnostics = arena.allocate(ADDRESS);
    var length = arena.allocate(JAVA_LONG);
    int code = (int) load.invokeExact(req, (long) request.length, grammar, diagnostics, length);
    if (code < 0) throw new IllegalStateException("peghs_grammar_load: " + code);
    var d = diagnostics.get(ADDRESS, 0).reinterpret(length.get(JAVA_LONG, 0));
    String json = new String(d.toArray(JAVA_BYTE), "UTF-8");
    free.invokeExact(diagnostics.get(ADDRESS, 0));
    // peghs_parse and peghs_grammar_free are called in the same way.
}
```

### .NET (unchecked)

P/Invoke calls the dynamic library; put the files of `lib/shared/` beside the application, or resolve `peghs` with `NativeLibrary.SetDllImportResolver`.
F# declares the same functions with `[<DllImport("peghs")>]`.

```csharp
using System.Runtime.InteropServices;

static class Peghs
{
    const int PEGHS_JSON = 0;

    [DllImport("peghs")]
    public static extern int peghs_grammar_load(byte[] request, nuint len, out IntPtr grammar,
                                                out IntPtr diagnostics, out nuint diagnosticsLen);
    [DllImport("peghs")]
    public static extern int peghs_parse(IntPtr grammar, byte[] input, nuint len, int format,
                                         out IntPtr output, out nuint outputLen);
    [DllImport("peghs")] public static extern void peghs_free(IntPtr bytes);
    [DllImport("peghs")] public static extern void peghs_grammar_free(IntPtr grammar);

    /// The code and the JSON of an input.
    public static (int, byte[]) ParseJson(IntPtr grammar, byte[] input)
    {
        int code = peghs_parse(grammar, input, (nuint)input.Length, PEGHS_JSON, out var output, out var length);
        var bytes = new byte[(int)length];
        if (output != IntPtr.Zero) Marshal.Copy(output, bytes, 0, bytes.Length);
        peghs_free(output);
        return (code, bytes);
    }
}
```

## Commands

`peg-hs` has a subcommand for each purpose ([ADR 0037](docs/adr/0037-cli-subcommands.md)).
`peg-hs help COMMAND` shows the options and examples of a command.
An option that takes a value takes it as `--output FILE` or as `--output=FILE`.
Files are read and written as UTF-8, whatever the locale ([ADR 0045](docs/adr/0045-fixes-before-v0-1-0.md)).

| Command | Purpose |
|---|---|
| `peg-hs gen GRAMMAR.hpeg [-o FILE] [--target haskell\|rust]` | generate a Haskell module (default) or a safe arena-backed Rust parser module from a grammar |
| `peg-hs fmt [FILE\|DIR...]` | format grammars in one style |
| `peg-hs lint [FILE\|DIR...]` | warn of what is a mistake in grammars, and note what can be simpler |
| `peg-hs label GRAMMAR.hpeg [--write]` | insert labels where they are shown to be safe |
| `peg-hs parse GRAMMAR.hpeg INPUT` | parse an input and show its AST or syntax tree |
| `peg-hs test [GRAMMAR.hpeg\|DIR...] [--accept]` | parse the examples of grammars and compare the results with the expected ones |
| `peg-hs lsp` | run the language server on standard input and output |
| `peg-hs ffi GRAMMAR.hpeg -o DIR [--prefix NAME]` | write the sources of a C library of a grammar ([Using a grammar from C and Rust](#using-a-grammar-from-c-and-rust)) |
| `peg-hs highlight GRAMMAR.hpeg --format FORMAT` | generate a TextMate grammar or report reference ranges |

The exit status is 0 on success and 2 for a mistake in the use of a command, such as `ffi` without `-o` or with a `--prefix` that is not of `[a-z_][a-z0-9_]*`.
It is 1 for an error in a grammar, a file that cannot be read or written, a warning of `lint`, an unformatted file found by `fmt --check`, a warning with `gen --Werror`, an example that `test` finds failing, and a grammar that `ffi` does not support (with `%env`, with a `%module` of `PegHsFfi` or `Peg.Runtime`, or with a default prefix that is not of `[a-z_][a-z0-9_]*`).

### gen

`gen` checks the grammar and writes the module.
Without an output path, it is the grammar's path with the extension `.hs` (or `.rs` with `--target rust`).

With `--target rust` ([ADR 0154](docs/adr/0154-arena-backed-c-or-rust-codegen.md), Phase 1 MVP), `gen` emits a self-contained, `std`-only, `#![forbid(unsafe_code)]` arena-backed Rust parser module with no external crates.
The generated `ParserArena` reuses its buffers across parses via `reset()` and writes `PEGHS_CBOR_CST` bytes (`ast: null`, returning `0` on ok, `1` on syntax errors, and `2` on invalid UTF-8).
In Phase 1, `--target rust` ignores Haskell actions and `%{ }%` blocks, rejects parameterized rules, and rejects semantic predicates (`EPred`) unless `--ignore-predicates` is passed.
`--ignore-predicates` requires `--target rust` (otherwise `gen` exits with status 2).
Other options such as `--export` and `--debug-entry` apply to the default Haskell target.

The generator warns of labels that may reject valid input ([ADR 0028](docs/adr/0028-label-safety-check.md)).
With `--Werror`, a warning makes it fail without writing the module.
`%safe label` in the grammar silences the warning of a label that the author checked.

With `--export NAME`, the module exports only the names given, together with the names of `%export` ([ADR 0061](docs/adr/0061-select-generated-exports.md)).
`NAME` is an entry point (`parse`, `parseExpr`, `parseSyntaxRecover` and so on) or a name of `%syntax` (`nameOfSyntaxKind`, a syntax kind, a wrapper type without `(..)`, a cast or an accessor), and the option can be given more than once.
The module leaves out the rules and other declarations that only the other names use.
The blocks of `%{ }%` are always kept, so a name of the generator that they refer to must be given to `--export` too.
When declarations are left out, imports and functions of `%{ }%` that only their actions used become unused; the module then turns off the warnings of unused imports and top-level bindings. Generate without `--export` to see those warnings of the grammar's own code ([ADR 0062](docs/adr/0062-warnings-of-pruned-generated-modules.md)).
A name that the generator does not define is an error of the grammar, reported at line 1, column 1.

```sh
peg-hs gen grammar/Doc.hpeg --export parseSyntaxRecover --export nameOfSyntaxKind -o src/Doc/Parser.hs
```

A grammar is code: the Haskell of its blocks, actions and predicates runs with your rights when the generated module is compiled and used, so generate only grammars you trust as you would trust their Haskell.
Values outside those blocks go into the module too: the value of `%module`, the items of `%export` and the names of the grammar file and of the output.
peg-hs checks them and rejects values that would read as Haskell declarations ([ADR 0080](docs/adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)).
`%module` takes a module name (`A.B.C`), and `%export` takes items of an export list: a name that may be qualified (`evalExpr`, `Expr`, `M.f`), a type name with `(..)` or with names and operators in parentheses (`Expr(..)`, `Expr(Add, Mul)`), an operator in parentheses (`(+++)`), any of these after `type` or `pattern` (`type (:+)`, `pattern P`), and `module` with a module name (`module Data.Text`).
The export check rejects qualified `do` and reserved symbols such as `(->)`. It reads the grammar’s `%language` directives in order to decide whether qualified `mdo` (`RecursiveDo` or `DoRec`) and arrow operators such as `(-<)` (`Arrows`) are reserved. Compiler flags supplied after generation can change how GHC parses these exports.
An item outside these forms, such as one with `--`, `{-` or `where`, is an error at the item.
The replacement module name passed to `--strip-labels` must also be a valid Haskell module name, such as `Test.NoLabels`.
A file name with a control character (U+0000 to U+001F, or U+007F), such as a newline, is an error at line 1, column 1, and nothing is written.

### fmt

`fmt` formats grammars in place, in one fixed style ([ADR 0032](docs/adr/0032-grammar-formatter.md)).
No option chooses the style. Comments are kept.
`--check` writes nothing; it lists the files that are not formatted, and fails if there are any. It is for checks in CI.

A directory among the arguments stands for the `.hpeg` files under it.
Files with the old extension `.peg` are not looked for, since other PEG tools use it too; a file given by name is taken whatever its extension ([ADR 0050](docs/adr/0050-hpeg-extension.md)).
Without arguments, `fmt` takes every `.hpeg` file under the current directory.
Either way, directories whose name starts with `.` and `dist-newstyle` are skipped.
The search does not follow symbolic links, to files or to directories, so it stays inside the directory it starts from and ends on cyclic links ([ADR 0077](docs/adr/0077-fixes-of-the-security-audit.md)).
A file given by name is read and written through its link, and a directory given by name is searched even if it is a link, but the links inside it are skipped.
To format a grammar placed by a link, name it.

### lint

`lint` warns of what is a mistake in grammars that pass the static checks ([ADR 0033](docs/adr/0033-grammar-linter.md)):
alternatives that are never tried or never succeed, alternatives that are the same as an earlier one, labels without effect inside a lookahead, and bindings that are not used.
The rules are fixed, and no warning can be silenced: every warning goes away by fixing the grammar, and any warning makes `lint` fail.
Besides warnings, `lint` gives infos of what is not a mistake but can be simpler.
Infos are shown only with `--verbose`, written with `info:` in place of `warning:`, and never make `lint` fail ([ADR 0067](docs/adr/0067-lint-info-with-verbose.md)).
`omittable-unit-action` points at a `{ () }` that can be omitted: in a rule of type `()`, an alternative without a value other than unit may omit its action, and its value is `()` ([ADR 0063](docs/adr/0063-omit-unit-actions.md), [ADR 0064](docs/adr/0064-unit-rules-always-return-unit.md)).
`omittable-identity-action` points at an action that only returns a binding, as in `'(' e:Expr ')' { e }`, where the alternative returns the same value without the binding and the action; it is not given in grammars with `%syntax`, where a binding also names an accessor of the syntax tree ([ADR 0065](docs/adr/0065-omittable-identity-actions.md)).
`omittable-unit-annotation` points at a type annotation `A :: ()`, which a rule without a type annotation has anyway; it is not given for rules with parameters and templates ([ADR 0066](docs/adr/0066-omit-unit-type-annotations.md)).
The language server reports infos with the severity Hint, which most editors show faintly.
It chooses files as `fmt` does, and its search does not follow symbolic links either ([ADR 0077](docs/adr/0077-fixes-of-the-security-audit.md)).
A grammar that imports libraries is checked with them, and only the warnings in the grammar itself are shown; a library is checked on its own, so its warnings are shown once, at the library ([ADR 0092](docs/adr/0092-import-rules-from-other-grammars.md)).

### label

`label` finds the positions where the label check shows that a label cannot reject valid input, and lists the labels there as `FILE:LINE:COLUMN: ^NAME` ([ADR 0054](docs/adr/0054-automatic-label-insertion.md)).
With `--write`, it also writes them in the grammar, keeping comments and spaces.
The labels do not change the language, and they do not recover: the author writes `%recover` and a recovery rule for the labels to recover from (a code action of the language server adds a skeleton).

- A label is named `RULE_TARGET`: the rule referred to, the text of a literal of identifier characters, or the name of a literal of one symbol (such as `rparen`). `peg-hs help label` shows the table
- `--rule RULE` inserts only in that rule. It can be given more than once
- Nothing is inserted inside a label with a recovery rule, or in the rules it calls
- Nothing is inserted in alternatives that are the same as another alternative of their rule, so that the warning `duplicate-alternative` of `lint` stays ([ADR 0094](docs/adr/0094-fixes-of-recovered-labels-duplicate-alternatives-and-incremental-quotes.md))
- `peg-hs gen` does not warn about the labels inserted: the grammar with them is checked as `gen` checks it, and the labels warned about are left out ([ADR 0086](docs/adr/0086-inserted-labels-pass-the-label-check.md))
- Near rules that test characters with semantic predicates, and in left recursion, the check cannot show labels to be safe, and none is inserted. The Lua grammar, for one, gets no label

To see that the language has not changed on your own inputs, put them as examples of the grammar and run `peg-hs test` before and after inserting the labels, or after editing labels by hand (see [test](#test)).

### parse

`parse` parses an input and shows the value of the start rule (the AST, by default) or the lossless syntax tree (the CST, with `--format cst`) ([ADR 0036](docs/adr/0036-parse-command.md)).
It compiles the generated parser with the `ghc` on `PATH` and caches the executable under `$XDG_CACHE_HOME/peg-hs/parse`, so GHC runs only the first time for each grammar.

- The AST needs a `Show` instance of the type of the start rule. Without one, use `--format cst`.
- `--entry RULE` parses with a rule of `%entry`.
- When the Haskell of the grammar imports modules of the project, pass the search path, as in `--ghc-arg -isrc`. To use the packages of a cabal project, run `cabal exec -- peg-hs parse ...`. `parse` does not look for modules in the current directory: to use the modules there, pass `--ghc-arg -i.` too ([ADR 0157](docs/adr/0157-isolate-ghc-import-path-of-parse.md)).
- Characters outside ASCII in strings are shown as themselves, not as escapes.

With `--interpret`, `parse` does not compile: it interprets the grammar and shows the CST, the same output, errors and exit status as `--format cst` ([ADR 0090](docs/adr/0090-grammar-interpreter-without-ghc.md)).
It needs no `ghc` and uses no cache, so it answers at once after each change of the grammar.

```sh
peg-hs parse --interpret grammar/Calc.hpeg input.txt
```

- The interpreter does not run the actions, so it shows no AST: `--format ast`, `--format all` and `--ghc-arg` are usage errors with `--interpret`.
- Semantic predicates and the arguments of rules are Haskell; the interpreter evaluates only `True`, `False` and comparisons (`==`, `/=`, `<`, `<=`, `>`, `>=`) of terms, a term being `a`, `a + b` or `a - b` where each of `a` and `b` is a decimal integer, a parameter of the rule of type `Int`, or `_col`. A parameter that predicates do not read may take any argument, since only actions use it.
- A grammar with other predicates, or that passes other arguments to a parameter that predicates read, is an error at each such predicate and argument; leave out `--interpret` to compile it. The interpreter never takes such a predicate as true or false.
- A grammar with `%env` works with `--interpret` when its predicates do not read `_env`.
- `--ignore-predicates` (only with `--interpret`) ignores the predicates that the interpreter cannot evaluate instead of rejecting the grammar: each succeeds without reading input, and gives the warning `the predicate &{ e } is ignored` ([ADR 0113](docs/adr/0113-c-library-of-the-grammar-interpreter.md)). The grammar may then accept more inputs, or reject valid ones; a grammar without such predicates gives the same output.
- `--no-ast` (only with `--interpret` and `--format json` or `cbor`) writes `null` for the AST without parsing it, for tools that read only the CST and the syntax errors; the CST, the errors and the exit status are unchanged ([ADR 0135](docs/adr/0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md)).

`--format json` writes the CST, the AST and the syntax errors as one line of JSON, for tools written in other languages; the JSON is the same with or without `--interpret` ([ADR 0105](docs/adr/0105-json-output-of-the-parse-command.md)).
It parses with recovery from syntax errors, and exits with 1 if there are any.
The AST has the values of the rules without type annotations and actions, and `null` for the values that only Haskell computes.

`--format cbor` writes the same value as `--format json` as one CBOR data item (RFC 8949), without a newline, and keeps the order of the members of the JSON in its maps ([ADR 0107](docs/adr/0107-cbor-output-of-the-parse-command.md)).
Integers and lengths are in their shortest forms, and there are no indefinite lengths, tags or floating-point numbers.
The exit status and the standard error are those of `--format json`, and when `--format json` writes no JSON, `--format cbor` writes nothing to the standard output.

Both parse paths write the CBOR data item incrementally, so a pipe can receive bytes as they are encoded.
For example, `peg-hs parse --format cbor Grammar.hpeg input.txt | tee result.cbor >/dev/null` copies the output to a file ([ADR 0128](docs/adr/0128-stream-cbor-output.md)).

### test

`test` parses the examples of a grammar and compares the results with the expected ones ([ADR 0091](docs/adr/0091-grammar-test-command.md)).
The examples of `NAME.hpeg` are in the directory `NAME.cases` beside it, one input to a file.

```text
Expr.hpeg
Expr.cases/
  sum.in        an input
  sum.cst       sum.in is accepted, with this syntax tree
  dangling.in
  dangling.err  dangling.in is rejected, with this error
  Term/         examples parsed with the rule Term of %entry
    digit.in
    digit.cst
```

- An input `X.in` is parsed as it is, without escapes or separators. A newline at its end is part of the input. It is read as UTF-8, and a byte order mark at its start is skipped.
- `X.cst` expects the input to be accepted, with the syntax tree that `peg-hs parse --format cst` shows. `X.err` expects it to be rejected, with the error as one line, such as `1:3: expected [0-9]`. An empty `X.err` only checks that the input is rejected, so the example does not fail when an ADR improves the wording of errors.
- A newline at the end of `X.cst` and `X.err` does not count; every other difference does, spaces included.
- The examples directly in `NAME.cases` are parsed with the start rule, and those in `NAME.cases/RULE` with the rule `RULE` of `%entry`.
- An input with both `X.cst` and `X.err`, an expectation without its input, a directory whose name is not in `%entry`, and a directory inside the directory of a rule are errors. Files of other extensions are ignored, so notes can sit beside the examples.
- The grammars are chosen as `fmt` and `lint` choose them. Of the grammars found in directories, those without `NAME.cases` are skipped; a grammar given by name without it is an error.

Passed examples are not shown. Each failed example is written to standard output, then the number of examples:

```text
Expr.cases/new.in: no expectation; run peg-hs test --accept to record the result
Expr.cases/one.err: expected a rejection, but the input was accepted
Expr.cases/sum.cst:4: the syntax tree differs
  expected:     TEXT@1..2 "-"
  actual:       TEXT@1..2 "+"
Expr.cases/three.cst: expected acceptance, but 1:5: expected [0-9]
2 passed, 4 failed
```

For a syntax tree, only the first line that differs is shown as it is, indentation included, with its line number in the expectation; `(end of file)` stands for the side that ends first.
For an error, the expected and the actual lines are shown.
`test` fails with 1 when an example fails or has no expectation, so it can run as it is in CI.

`--accept` writes the results as the expectations instead of comparing them: `X.cst` for an accepted input and `X.err` for a rejected one, removing the expectation of the other kind.
An empty `X.err` of a rejected input stays empty, and a file that the result matches is not rewritten.
The files written and removed are listed.
To add an example, put `X.in`, run `peg-hs test --accept`, read what was written, and check it with `git diff` before committing; whether the expectation is right is for the author to judge.

The examples are parsed by the interpreter of `parse --interpret`, without GHC.
A grammar that the interpreter cannot parse with, such as one with a predicate it cannot evaluate, is compiled and cached as `parse` does, and needs `ghc` on `PATH`; `--ghc-arg` passes arguments to it.
The way depends only on the grammar: the same grammar and examples take the same way in any environment, and no example is skipped.
A grammar with `%env` is tested only when the interpreter can parse with it (when its predicates do not read `_env`), and is an error otherwise.

### lsp

`lsp` is a language server that speaks the Language Server Protocol on standard input and output ([ADR 0035](docs/adr/0035-language-server.md)).
Editors run it; the next section has their settings.
When changes arrive faster than it checks them, it checks only the last version and sends its diagnostics ([ADR 0070](docs/adr/0070-faster-checks-in-the-language-server.md)).
Editors send only the changed parts of a document, and the server parses again only the top-level items that changed ([ADR 0071](docs/adr/0071-incremental-parsing-in-the-language-server.md)).
CI measures the edit latency of the server with the Memo and Golem grammars: twelve cases, an edit at the start, the middle and the end of a document, each until the diagnostics and until the semantic tokens.
A pull request that changes a benchmark input fails CI when the median of a case of its head is above 16 ms, the budget in [docs/budgets.md](docs/budgets.md) ([ADR 0102](docs/adr/0102-judge-performance-budgets-in-ci.md)).
After such a change reaches main, CI measures it again and records any case above 16 ms in a tracking issue ([ADR 0099](docs/adr/0099-open-an-issue-for-lsp-median-latency.md)).
A message whose JSON nests arrays and objects deeper than 256 levels is answered with the parse error -32700, and the server goes on with the next message ([ADR 0080](docs/adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)).

## Editors

An editor gets four tools for grammars: the language server, lint, formatting and syntax highlighting.
The settings below set up all four, and format a grammar on every save by default, since `fmt` has only one style ([ADR 0069](docs/adr/0069-richer-highlighting-and-format-on-save.md)).

A grammar can record rule categories with [`%highlight`](docs/syntax.en.md#directives).
Run `peg-hs highlight Language.hpeg --format textmate` to generate `language.tmLanguage.json`, or `--format tree-sitter` to generate a lexical tree-sitter grammar directory. Use `--format ranges --input FILE` to inspect the reference ranges in UTF-8 bytes.
[ADR 0124](docs/adr/0124-generate-highlighting-definitions.md) and [ADR 0143](docs/adr/0143-extend-highlighting-for-self-hosted-grammar.md) describe how those annotations feed editor definitions.

`editors/` has the TextMate and lexical tree-sitter grammars generated from `packages/peg-grammar/grammar/Peg.hpeg`, and a VS Code extension ([ADR 0034](docs/adr/0034-syntax-highlighting.md), [ADR 0124](docs/adr/0124-generate-highlighting-definitions.md)).
The TextMate and tree-sitter grammars are also in the releases: `peg-hs-editors-<version>.tar.gz` on [Releases](https://github.com/tett23/peg-hs/releases), and `editors/` in the archive of the executable. The tree-sitter grammar there has its generated parser, so Neovim and Helix build it without the tree-sitter CLI. In the settings below, `/path/to/peg-hs/editors/tree-sitter-hpeg` can be the `tree-sitter-hpeg/` of an extracted archive ([ADR 0073](docs/adr/0073-editor-grammars-in-releases.md)).
They color comments, directives, literals, character classes, identifiers, bindings, operators, labels, constructors, punctuation, and the Haskell inside verbatim blocks and actions (`embed haskell`).
The Haskell of a grammar (verbatim blocks and actions) is highlighted by the editor's Haskell grammar.
The tree-sitter grammar is lexical, so it does not include folds, indents or locals queries.

The language server `peg-hs lsp` reports the errors and warnings of `gen` and `lint` as a grammar is edited, and formats it with `fmt`.
It also provides semantic tokens, go to definition, find references, hover and document symbols.
Its semantic tokens tell the rules, labels and the module in the arguments of directives apart, and the constructor names and the classes of `%deriving`.
Its hover shows the type of a rule, including the type inferred or the declaration of the type generated for a rule without a type annotation, and the type of a constructor.
Its code actions add the labels of `label`, and add `%recover` with a skeleton of a recovery rule to a label without one ([ADR 0054](docs/adr/0054-automatic-label-insertion.md)).
Another code action writes out the default constructor names of a rule as `@Name`, so that they stay when the alternatives change ([ADR 0075](docs/adr/0075-generated-types-for-rules-without-actions.md)).
The skeleton's value is the typed hole `{ _ }`: GHC shows its type, and the author writes the value.

None of the settings below has been checked by hand in the editor yet (**unchecked**).
The results of checks go to `docs/editors/`, and an editor loses this mark when its check is recorded ([ADR 0044](docs/adr/0044-release-v0-1-0.md)).

### VS Code (unchecked)

`editors/vscode` is an extension with the TextMate grammar (`editors/textmate/hpeg.tmLanguage.json`) that starts the language server.
It is not on the Marketplace yet, so install it from the repository: install its dependencies, link it into the directory of extensions, and restart VS Code.
If `peg-hs` is not on `PATH`, the setting `peg-hs.path` points at the executable.
Write `peg-hs.path` in your user settings: it has the scope `machine`, so the settings of a workspace (`.vscode/settings.json`) cannot change it, and a repository cannot make VS Code run an executable of its choosing ([ADR 0080](docs/adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)).
The extension works in an untrusted workspace too (Restricted Mode), with the `peg-hs.path` of your user settings, since the language server only reads grammars, and the libraries they import from the directory of a grammar and below it, and does not run their Haskell.
The extension turns on `editor.formatOnSave` for the language `hpeg`, so a grammar is formatted on every save.
To turn it off, set `"[hpeg]": { "editor.formatOnSave": false }` in your settings.

```sh
(cd editors/vscode && npm ci)
ln -s "$PWD/editors/vscode" ~/.vscode/extensions/peg-hs
```

`editors/vscode/package.json` overrides the version of minimatch, a dependency of vscode-languageclient, with `^11.0.1`, which fixes the denial of service [GHSA-g3hv-75wg-m249](https://github.com/advisories/GHSA-g3hv-75wg-m249); vscode-languageclient itself still asks for `^10.2.6` ([ADR 0077](docs/adr/0077-fixes-of-the-security-audit.md)).
minimatch 11 removed `makeRe()`, which vscode-languageclient calls only when the language server sends glob patterns: for file operations, diagnostic filters or notebook documents.
`peg-hs lsp` declares none of these, and a test of peg-lsp fails if it starts to.
The override goes away when vscode-languageclient accepts a fixed minimatch.

### Neovim (unchecked)

Put `peg-hs` on `PATH` first ([Installation](#installation)); the language server and the linter run it.
Then register the file type:

```lua
vim.filetype.add({ extension = { hpeg = 'hpeg' } })
```

#### Language server

The language server is set up with `vim.lsp.config` of Neovim 0.11 or later; no plugin is needed.
The autocommand formats a grammar with `fmt` on every save.

```lua
vim.lsp.config('peg_hs', { cmd = { 'peg-hs', 'lsp' }, filetypes = { 'hpeg' }, root_markers = { '.git' } })
vim.lsp.enable('peg_hs')
vim.api.nvim_create_autocmd('BufWritePre', { pattern = '*.hpeg', callback = function() vim.lsp.buf.format() end })
```

As a grammar is edited, it reports the errors of `gen` as errors, the warnings of `lint` as warnings, and the infos of `lint` as hints, which Neovim shows faintly.
`vim.lsp.buf.format()` also formats it at any time.

#### Lint without the language server

To run `peg-hs lint` without the language server, register it with [nvim-lint](https://github.com/mfussenegger/nvim-lint).
`peg-hs lint` reads the file from disk, so it runs on opening and saving the file, and on leaving insert mode.
It is given `--verbose` so that the infos are shown too; leave it out to see only errors and warnings.

```lua
local lint = require('lint')
lint.linters.peg_hs = {
  cmd = 'peg-hs',
  args = { 'lint', '--verbose' },
  stdin = false,
  append_fname = true,
  stream = 'stderr',
  ignore_exitcode = true,
  parser = require('lint.parser').from_errorformat(
    '%f:%l:%c: %trror: %m,%f:%l:%c: %tarning: %m,%f:%l:%c: %tnfo: %m',
    { source = 'peg-hs' }
  ),
}
lint.linters_by_ft.hpeg = { 'peg_hs' }
vim.api.nvim_create_autocmd('FileType', { pattern = 'hpeg', callback = function() lint.try_lint() end })
vim.api.nvim_create_autocmd({ 'BufWritePost', 'InsertLeave' }, { pattern = '*.hpeg', callback = function() lint.try_lint() end })
```

Use either the language server or nvim-lint: both report the same warnings, so with both they appear twice.

#### Highlighting

For highlighting, register the tree-sitter grammar `editors/tree-sitter-hpeg` with nvim-treesitter (the main branch).
A `User TSUpdate` autocommand gives the place of the grammar and its directory of queries; then run `:TSInstall hpeg` in Neovim.
Building the grammar needs the tree-sitter CLI.
nvim-treesitter does not turn highlighting on by itself, so a `FileType` autocommand calls `vim.treesitter.start()`.
The same autocommand sets the folds of Neovim and the indents of nvim-treesitter from the queries.

The grammar can be installed from GitHub, without a clone ([ADR 0074](docs/adr/0074-neovim-tree-sitter-from-github.md)).
It installs the grammar of the release tag in `revision`.
With the tag of the same version as the language server (`peg-hs lsp`), highlighting and diagnostics follow the same version of the notation.
With `revision`, `:TSUpdate` does not install it again until the tag changes.
Without `revision`, it installs the head of main, and `:TSUpdate` installs it again every time.
With `url`, `queries` is a path from the root of the repository, not from `location`.

```lua
vim.api.nvim_create_autocmd('User', { pattern = 'TSUpdate', callback = function()
  require('nvim-treesitter.parsers').hpeg = { install_info = {
    url = 'https://github.com/tett23/peg-hs',
    location = 'editors/tree-sitter-hpeg',
    queries = 'editors/tree-sitter-hpeg/queries',
    revision = 'v0.1.0-rc9',
  } }
end })
vim.api.nvim_create_autocmd('FileType', { pattern = 'hpeg', callback = function()
  vim.treesitter.start()
  vim.wo.foldmethod = 'expr'
  vim.wo.foldexpr = 'v:lua.vim.treesitter.foldexpr()'
  vim.bo.indentexpr = "v:lua.require'nvim-treesitter'.indentexpr()"
end })
```

To install it from a clone, or from an extracted archive of a release ([Installation](#installation)), register it in the `TSUpdate` autocommand above with `path` instead:
With `path`, `queries` is a path from `path`.

```lua
require('nvim-treesitter.parsers').hpeg = {
  install_info = { path = '/path/to/peg-hs/editors/tree-sitter-hpeg', queries = 'queries' },
}
```

To highlight the Haskell fragments, such as actions and verbatim blocks, install the haskell parser too (`:TSInstall haskell`).
Without it, the Haskell fragments are not highlighted.

With the old version of nvim-treesitter (the master branch), register it with `get_parser_configs()`.
The grammar has an external scanner (`src/scanner.c`), so `files` lists two files; copy the queries to `queries/hpeg/` on the runtime path.

```lua
require('nvim-treesitter.parsers').get_parser_configs().hpeg = {
  install_info = { url = '/path/to/peg-hs/editors/tree-sitter-hpeg', files = { 'src/parser.c', 'src/scanner.c' } },
  filetype = 'hpeg',
}
```

### Helix (unchecked)

Add the language, the grammar and the language server to `languages.toml`, and run `hx --grammar build`.
Copy the queries `highlights.scm` and `injections.scm` to `runtime/queries/hpeg/`.
With `auto-format = true`, Helix formats a grammar with the language server on every save.
Formatting on save is one of the things to check by hand in Helix ([ADR 0044](docs/adr/0044-release-v0-1-0.md)).

```toml
[[language]]
name = "hpeg"
scope = "source.hpeg"
file-types = ["hpeg"]
comment-token = "#"
language-servers = ["peg-hs"]
auto-format = true

[[grammar]]
name = "hpeg"
source = { path = "/path/to/peg-hs/editors/tree-sitter-hpeg" }

[language-server.peg-hs]
command = "peg-hs"
args = ["lsp"]
```

## WebAssembly

Every release has `peg-hs.wasm`, a WASI preview1 reactor that analyses, generates and formats grammars in a browser or in Deno ([ADR 0078](docs/adr/0078-grammar-analysis-in-wasm.md)).
The name has no version; the tag of the release tells the version, and `SHA256SUMS` of the same release has its checksum.
It does what `peg-hs gen` and `peg-hs fmt` do with a grammar given as text, and parses inputs with the interpreter of grammars, which needs no GHC ([ADR 0090](docs/adr/0090-grammar-interpreter-without-ghc.md)).
`scripts/build-wasm.sh` builds it with the toolchain of [ghc-wasm-meta](https://gitlab.haskell.org/haskell-wasm/ghc-wasm-meta) at a fixed commit, which `nix shell` provides:

```sh
nix shell "gitlab:haskell-wasm/ghc-wasm-meta/8079eb96bbc63823d99ad8acaff0765532625474?host=gitlab.haskell.org#all_9_10" \
  -c scripts/build-wasm.sh peg-hs.wasm
```

### Exports

| Name | Type | Use |
| --- | --- | --- |
| `memory` | memory | The linear memory |
| `_initialize` | `() -> ()` | Initialises the reactor; call it once, first |
| `hs_init` | `(i32, i32) -> ()` | Initialises the Haskell runtime; call `hs_init(0, 0)` once, after `_initialize` |
| `malloc` | `(i32) -> i32` | Allocates linear memory |
| `free` | `(i32) -> ()` | Frees a block of `malloc`, or one that `analyze`, `format` or `parse` returned |
| `analyze` | `(i32, i32) -> i32` | Analyses a grammar and generates its module |
| `format` | `(i32, i32) -> i32` | Formats a grammar |
| `parse` | `(i32, i32) -> i32` | Parses an input with a grammar, without GHC |

`analyze`, `format` and `parse` take the address and the length in bytes of a request: JSON in UTF-8.
They return the address of a new block, whose first 4 bytes are the length in bytes of the response (an unsigned little-endian integer), followed by the response, JSON in UTF-8, except for a `parse` request whose `format` is `"cbor"`, whose response is CBOR ([ADR 0112](docs/adr/0112-output-formats-of-the-wasm-parse.md)).
The request is copied before the function returns, so it can be freed then; free the response after reading it.
An exception in Haskell does not stop the wasm: the response is `{"error": "internal error: ..."}`, as a CBOR map for a `parse` request whose `format` is `"cbor"`.
A length that is negative, or that reaches past the end of the linear memory from the address, is not read: the response is `{"error": "the request is outside the memory"}` ([ADR 0080](docs/adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)).

```js
const { instance } = await WebAssembly.instantiateStreaming(fetch("peg-hs.wasm"), { wasi_snapshot_preview1: wasi });
const ex = instance.exports;
ex._initialize();
ex.hs_init(0, 0);

// The response as JSON; that of parse with "format": "cbor" is CBOR, not JSON.
const call = (name, request) => {
  const bytes = new TextEncoder().encode(JSON.stringify(request));
  const p = ex.malloc(bytes.length);
  new Uint8Array(ex.memory.buffer, p, bytes.length).set(bytes);
  const r = ex[name](p, bytes.length);
  ex.free(p);
  const n = new DataView(ex.memory.buffer).getUint32(r, true);
  const response = JSON.parse(new TextDecoder().decode(new Uint8Array(ex.memory.buffer, r + 4, n)));
  ex.free(r);
  return response;
};
call("analyze", { grammar: "%module Calc\n..." });
```

### Requests and responses

The request of `analyze`:

```json
{"grammar": "%module Calc\n...", "sourceName": "Calc.hpeg", "outputName": "Calc.hs", "debugEntry": false}
```

- `grammar` (required): the text of the grammar.
- `sourceName` (default `Grammar.hpeg`): the name of the grammar file that the `LINE` pragmas name, the path given to `peg-hs gen`. Diagnostics also use this name for positions in the root grammar.
- `outputName` (default `sourceName` with the extension `.hs`): the name of the generated file, the `-o` of `gen`.
- `debugEntry` (default `false`): the `--debug-entry` of `gen`.
- `imports` (default `{}`): the texts of the libraries that the grammar imports, by the paths of its `%import`s, such as `{"lex/Ident.hpeg": "%library\n..."}` ([ADR 0092](docs/adr/0092-import-rules-from-other-grammars.md)). The WebAssembly reads no file: a path not in `imports` is the error `cannot import lex/Ident.hpeg: no such file`.

The response:

```json
{
  "diagnostics": [{"severity": "error", "line": 3, "column": 7, "message": "undefined rule Term"}],
  "ast": {"kind": "Grammar", "line": 1, "column": 1, "text": null, "children": []},
  "types": "data Expr = Add Expr Term | Expr2 Term\n  deriving (Eq, Show)",
  "module": null
}
```

- `diagnostics`: the errors and warnings, with `severity` `"error"` or `"warning"`. `line` and `column` start at 1, and a column counts code points (a tab is one), as `peg-hs` writes them. `message` is what `peg-hs gen` writes after `file:line:column: error: `. The warnings are those of the labels that `gen` reports; the warnings of `peg-hs lint` are not there. A diagnostic in a library also has `"file"`, the path of its `%import`.
- `ast`: the syntax tree of the grammar as written, before the templates are expanded, or `null` when the grammar does not parse.
- `types`: the declarations of the generated types ([ADR 0075](docs/adr/0075-generated-types-for-rules-without-actions.md)) in the order of their rules, separated by blank lines; the empty string when the grammar has none, and `null` when its templates do not expand. It is there even when the checks find errors.
- `module`: the generated module, byte for byte the file that `peg-hs gen` writes for the same request, or `null` when there are errors.

The request of `format` is `{"grammar": "..."}`, and its response is `{"text": "...", "diagnostics": [...]}`.
`text` is what `peg-hs fmt` writes, or `null` with errors in `diagnostics`.
The request of `parse` is `{"grammar": "...", "input": "...", "entry": null}`, where `entry`, a rule of `%entry`, may be left out or `null` for the start rule, and `imports` gives the libraries as for `analyze`.
The optional `sourceName` names the root grammar in diagnostics and defaults to `Grammar.hpeg`.
It parses the input as `peg-hs parse --interpret` does, and its response is:

```json
{
  "diagnostics": [],
  "accepted": true,
  "parseError": null,
  "tree": {"kind": "E", "start": 0, "end": 3, "label": null, "text": null, "children": []}
}
```

- `diagnostics`: the errors of the grammar, of the interpreter (the predicates and arguments it cannot evaluate), and of an `entry` that is not in `%entry`, in the form of those of `analyze`.
- `accepted`: whether the grammar accepts the input, or `null` when there are errors in `diagnostics`.
- `parseError`: for an input the grammar rejects, `{"line", "column", "offset", "expected", "label", "message"}`. `line` and `column` start at 1 and the column counts code points; `offset` is in bytes of UTF-8. `expected` lists what was expected as `peg-hs parse` writes each one, `label` is the label that stopped the parse or `null`, and `message` is the whole message of `peg-hs parse`. Otherwise `null`.
- `tree`: for an input the grammar accepts, its CST, otherwise `null`. Nodes and tokens are objects of the same shape: `kind` is the rule name, or `TEXT` and `ERROR`; `start` and `end` are in bytes of UTF-8; `label` is the name of the binding or `null`; `text` is the text of a token and `null` for a node; `children` is empty for a token.

The request of `parse` may also have `format`, one of `"tree"`, `"cst"`, `"json"` and `"cbor"` ([ADR 0112](docs/adr/0112-output-formats-of-the-wasm-parse.md)).
Left out or `null`, it is `"tree"`, whose response is the one above.
The other three give what `peg-hs parse --interpret --format cst`, `json` and `cbor` write for the same grammar, input, `entry` and libraries; `diagnostics` is the same in all four.

- `"cst"`: `{"diagnostics": [...], "output": "...", "message": null}`. `output` is the tree that `peg-hs parse --interpret --format cst` writes to the standard output when the grammar accepts the input, and `message` the line that it writes to the standard error (without the newline) when the grammar rejects it; the other is `null`, and both are `null` when there are errors in `diagnostics`. The tree is for people to read; read `"json"` or `"cbor"` in programs.
- `"json"`: `{"diagnostics":[...],"result":R}`, where `R` is what `peg-hs parse --interpret --format json` writes, without its last newline: the CST, the AST and the syntax errors ([ADR 0105](docs/adr/0105-json-output-of-the-parse-command.md)). `R` is `null` when there are errors in `diagnostics`.
- `"cbor"`: one CBOR data item, the map `{"diagnostics": [...], "result": R}`, where `R` is the bytes that `peg-hs parse --interpret --format cbor` writes ([ADR 0107](docs/adr/0107-cbor-output-of-the-parse-command.md)), or `null` when there are errors in `diagnostics`. Its bytes are `0xA2`, the string `"diagnostics"`, the array of the diagnostics, the string `"result"` and `R`.

The request of `parse` may also have `predicates`: left out or `null`, the grammar is read as above, and `"ignore"` ignores the predicates that the interpreter cannot evaluate, as `peg-hs parse --interpret --ignore-predicates` does, in all four formats ([ADR 0113](docs/adr/0113-c-library-of-the-grammar-interpreter.md)).
Another value is the error `predicates is not "ignore" or null`.
With `"ignore"`, `diagnostics` has a warning for each ignored predicate, and the other members are those of a grammar without them; with errors, the warnings come before the errors.

A request that is not JSON or not UTF-8, has no `grammar` (or no `input` for `parse`), or has a member of another type gets `{"error": "..."}` only.
A `format` that is not one of the four gets `{"error": "format is not one of tree, cst, json or cbor"}`.
`parse` reads `format` first: once it is `"cbor"`, the errors of the rest of the request and the exceptions are the CBOR map `{"error": "..."}`, whose first byte is `0xA1`.
The errors read before `format` is known (a request that is not JSON or not UTF-8, or outside the memory, and a wrong `format`) are JSON.
So the first byte of a response of `parse` tells the two apart: `{` (`0x7B`) for JSON, and `0xA1` or `0xA2` for CBOR.
JSON whose arrays and objects nest deeper than 256 levels is not taken as JSON ([ADR 0080](docs/adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)).

### The syntax tree

Every node of `ast` has the same shape, for a tree view:

```json
{"kind": "Rule", "line": 5, "column": 1, "text": "Expr", "children": [...]}
```

`line` and `column` are `null` for the nodes whose location the syntax tree does not keep (most expressions); use the location of the nearest ancestor.
`text` is `null` for the nodes without one.

| `kind` | `text` | Location | `children` |
| --- | --- | --- | --- |
| `Grammar` | `null` | 1:1 | The directives, `Verbatim` and the rules, in the order of their locations |
| `Directive` | The name of the directive, such as `%module` | The directive | `Value`s (one for each name of `%export`, `%language`, `%deriving` and `%recover`; two for `%expect` and `%message`, the name and the string as written, with its quotes; none for `%syntax`) |
| `Verbatim` | The Haskell code of `%{ ... }%` | The code | none |
| `Value` | The value of a directive | The value | none |
| `Rule` | The name of the rule | The definition | `Parameter`, `TemplateParameter`, `Type`, `Alternative` |
| `Parameter` | `name :: Type` | The type | none |
| `TemplateParameter` | `name`, or `name :: a` with a type | `null` | none |
| `Type` | The type of a type annotation (only for rules with one) | The type | none |
| `Alternative` | `null` | The alternative | `Item`, `Action` and `Constructor`, in the order of their locations |
| `Action` | The Haskell code | The code | none |
| `Constructor` | The name after `@` | The name | none |
| `Item` | The name of the binding, or `null` | The element | One expression |
| `Literal` | The literal as written | `null` | none |
| `Class` | The character class as written | `null` | none |
| `Any` | `.` | `null` | none |
| `Reference` | The name of the rule | The reference | `Argument`s |
| `Argument` | The Haskell code of an argument | The argument | none |
| `Group` | `null` | `null` | `Sequence`s |
| `Sequence` | `null` | `null` | `Item`s |
| `Star`, `Plus`, `Optional`, `And`, `Not`, `Capture`, `Discard` | `null` | `null` | One expression |
| `Label` | The label | The label | One expression |
| `AndPredicate`, `NotPredicate` | The Haskell code | The code | none |
| `Template` | The name of the template | The call | The expressions of the arguments, then `Argument`s |

`Discard` does not appear in a grammar as written; it is in the table to cover every constructor of the expressions.

### Imports

The wasm imports only these functions of `wasi_snapshot_preview1`, and nothing of other modules:
`args_get`, `args_sizes_get`, `environ_get`, `environ_sizes_get`, `clock_time_get`, `clock_res_get`, `random_get`, `fd_write` (standard output and standard error only) and `proc_exit`.
The build now imports `environ_get`, `environ_sizes_get`, `clock_time_get`, `fd_write` and `proc_exit` of them.
The runtime of GHC and the C library also import 13 functions of files and polling, which none of the calls measured in [ADR 0079](docs/adr/0079-stub-wasi-imports-outside-the-contract.md) used.
`scripts/build-wasm.sh` replaces them with functions in the wasm (`wasm/stubs.wat`) that read no argument and return an error at once, so that a WASI with only the functions above loads it ([ADR 0079](docs/adr/0079-stub-wasi-imports-outside-the-contract.md)):

| Function | Returns |
| --- | --- |
| `fd_prestat_get` | `8` (`EBADF`): no directory is preopened |
| `fd_close`, `fd_fdstat_get`, `fd_fdstat_set_flags`, `fd_filestat_get`, `fd_filestat_set_size`, `fd_prestat_dir_name`, `fd_read`, `fd_seek`, `path_create_directory`, `path_filestat_get`, `path_open`, `poll_oneoff` | `52` (`ENOSYS`) |

## Migrating from the extension .peg

Grammar files were `.peg` until v0.1.0-rc1; they are `.hpeg` now, and the language of the editors is `hpeg` ([ADR 0050](docs/adr/0050-hpeg-extension.md)).

1. Rename the grammars: `git mv Grammar.peg Grammar.hpeg`.
2. Generate the modules again with the new paths, since a generated module records the path of its grammar.
3. Change the editor settings: the language and file type `peg` becomes `hpeg`, the tree-sitter grammar is `editors/tree-sitter-hpeg`, and the queries go to `queries/hpeg/`.

## Known limitations

- **Distribution**: executables are for Linux (x86-64) and macOS (arm64) only. On Windows, build from source. The packages are not on Hackage yet ([ADR 0044](docs/adr/0044-release-v0-1-0.md)).
- **Versions of GHC**: the packages and generated modules support GHC 9.10, 9.12 and 9.14. CI checks only 9.10, the version ghcup recommends; 9.12 and 9.14 were checked up to v0.1.0-rc2 ([ADR 0057](docs/adr/0057-recommended-ghc-only.md)). GHC 9.8 and earlier are not supported ([ADR 0045](docs/adr/0045-fixes-before-v0-1-0.md)).
- **Encoding**: grammars and inputs must be UTF-8. Convert files in other encodings first ([ADR 0045](docs/adr/0045-fixes-before-v0-1-0.md)). A program that uses a generated module can turn UTF-8 bytes into the input `Text` with `decodeInput` of `Peg.Runtime` ([ADR 0093](docs/adr/0093-utf8-bytestring-input.md)).
- **`peg-hs parse` and `%env`**: `parse` cannot handle grammars with `%env` (the read-only parse environment), since it has no way to give the value of the environment. With `--interpret`, it handles those whose predicates do not read `_env`. Check the others by calling the generated module from a program ([ADR 0036](docs/adr/0036-parse-command.md), [ADR 0090](docs/adr/0090-grammar-interpreter-without-ghc.md)).
- **GHC for `peg-hs parse`**: `parse` compiles the parser with the `ghc` on `PATH`, which must be GHC 9.10, 9.12 or 9.14 ([ADR 0036](docs/adr/0036-parse-command.md), [ADR 0045](docs/adr/0045-fixes-before-v0-1-0.md)). `--interpret` needs no GHC, but shows no AST and takes only grammars whose predicates it can evaluate ([ADR 0090](docs/adr/0090-grammar-interpreter-without-ghc.md)). The grammars of Lua, TOML and CommonMark in this repository and the grammar of the notation call Haskell functions in their predicates, so the interpreter does not take them.
- **Rules whose type names collide**: with `%syntax`, each rule has a type named after it, so two rules such as `expr` and `Expr` are an error. `peg-hs parse` always generates the syntax tree too, so it rejects such grammars even without `%syntax` ([ADR 0053](docs/adr/0053-type-names-of-rules-without-case.md)).
- **The check of labels is conservative**: it does not miss labels that may reject valid input, and in exchange it may warn of labels that are in fact safe. `%safe` silences the warning of a label that the author checked. The grammar of the notation itself has 23 `%safe` ([ADR 0028](docs/adr/0028-label-safety-check.md), [ADR 0038](docs/adr/0038-label-check-precision-and-strip-labels-entries.md)).
- **Libraries**: imports are one level deep, without qualified names, imports of chosen rules, or `..` in paths; rename a rule whose name collides. A library has no verbatim blocks, so the grammar that imports it imports the Haskell its actions use. The language server sees a change on the disk of a library that is not open when the grammar is opened again or edited ([ADR 0092](docs/adr/0092-import-rules-from-other-grammars.md)).
- **Rule templates**: the arguments of a template may use the parameters of the caller, but not its bindings; pass the value of a binding as a value argument. A template cannot be a rule of `%entry`, `%start` or `%recover` ([ADR 0031](docs/adr/0031-rule-templates.md), [ADR 0055](docs/adr/0055-templates-and-parameterized-rules-in-stages.md)).
- **The nesting of expressions**: an expression nests at most 256 levels deep. Each group, prefix and postfix operator, label and template call is a level, and a deeper expression is an error at the level that goes over the limit. The limit cannot be changed ([ADR 0080](docs/adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)).
- **The tree-sitter grammar**: an alternative with neither elements nor an action (`S <- 'a' /`) is an error. Such an alternative has no value, so `peg-hs gen` always rejects it too, and no valid grammar is shown as an error ([ADR 0045](docs/adr/0045-fixes-before-v0-1-0.md)).
- **The TextMate grammar**: its rules are regular expressions, so distinctions that depend on the context (the call `A(x)` and the sequence `A (x)`) are approximate. The semantic tokens of the language server distinguish them exactly ([ADR 0034](docs/adr/0034-syntax-highlighting.md)).
- **Editor settings**: the settings of the three editors above are not checked by hand yet ([ADR 0044](docs/adr/0044-release-v0-1-0.md)). The VS Code extension is not on the Marketplace.

## Documents

- [docs/syntax.en.md](docs/syntax.en.md): the `.hpeg` notation, with examples
- [docs/specifications.md](docs/specifications.md): the specification of the product
- [docs/adr/](docs/adr/): the records of design decisions (ADRs), in Japanese. Each item of the specification can be traced to its decision.
- [CONTRIBUTING.md](CONTRIBUTING.md): the development environment, tests, regenerating generated files, ADRs, adr-guard v0.14.0 setup, commits and the release procedure
- `CHANGELOG.md` of each package: the changes of each version

## License

[MIT](LICENSE).
The upstream data of the conformance tests is not committed: `scripts/fetch-conformance.sh` fetches it into `conformance/data/` before use, and `conformance/<language>/SOURCE` names its source and its license ([ADR 0123](docs/adr/0123-fetch-conformance-data-instead-of-committing.md)).
The table of character references in `conformance/data/whatwg-entities/`, which stays committed, follows its LICENSE.
