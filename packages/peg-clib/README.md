# libpeghs

libpeghs is the grammar interpreter of [peg-hs](https://github.com/tett23/peg-hs) as a C library.
A program in any language that can call C functions passes a `.hpeg` grammar as source text at run time, and gets the syntax tree, the AST derived from the grammar and the syntax errors of an input as JSON or CBOR.
The program needs no GHC: the archive includes the GHC runtime.
The design is root [ADR 0113](https://github.com/tett23/peg-hs/blob/main/docs/adr/0113-c-library-of-the-grammar-interpreter.md), root [ADR 0135](https://github.com/tett23/peg-hs/blob/main/docs/adr/0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md), and root [ADR 0146](https://github.com/tett23/peg-hs/blob/main/docs/adr/0146-reduce-stw-gc-pauses.md), and the API is described in the [specification](https://github.com/tett23/peg-hs/blob/main/docs/specifications.md#c-library-of-the-grammar-interpreter).

## Contents

- `include/peghs.h`: the header. It does not include `HsFFI.h`.
- `lib/libpeghs.a`: the static library.
- `lib/shared/`: `libpeghs.so` (`libpeghs.dylib` on macOS) and the shared libraries of GHC and the Haskell packages that it loads.
- `LICENSE`: the license of peg-hs. `licenses/`: the licenses of GHC and the Haskell packages in the libraries.

## API

```c
enum { PEGHS_JSON = 0, PEGHS_CBOR = 1, PEGHS_JSON_CST = 2, PEGHS_CBOR_CST = 3 };

int peghs_grammar_load(const uint8_t *request, size_t len, peghs_grammar **grammar,
                       uint8_t **diagnostics, size_t *diagnostics_len);
void peghs_grammar_free(peghs_grammar *grammar);
int peghs_parse(const peghs_grammar *grammar, const uint8_t *input, size_t len,
                int format, uint8_t **out, size_t *out_len);
void peghs_free(uint8_t *bytes);
const char *peghs_version(void);
```

`peghs_grammar_load` reads a request, a UTF-8 JSON object such as `{"grammar": "%module M\nS <- 'a'\n", "entry": null, "imports": {}}`.
It returns 0 with the grammar and an array of warnings, 1 with an array of errors, or 2 with `{"error": reason}` for a request that is not such an object.
The predicates that the interpreter cannot evaluate, which are Haskell expressions, are ignored: they succeed without reading input, and each gives a warning.
`peghs_parse` parses an input in UTF-8 (a byte order mark at the start is dropped) into JSON (`PEGHS_JSON`) or CBOR (`PEGHS_CBOR`), the output of `peg-hs parse --interpret --ignore-predicates`.
`PEGHS_JSON_CST` and `PEGHS_CBOR_CST` give the same with `--no-ast`: the AST is not parsed and `ast` is always `null`, and the syntax tree and the errors are those of `PEGHS_JSON` and `PEGHS_CBOR`.
They save the time of the parse of the AST for a program that reads only the syntax tree and the errors.
A library from before [ADR 0135](https://github.com/tett23/peg-hs/blob/main/docs/adr/0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md) returns -1 for them, and a program may then fall back to `PEGHS_JSON` or `PEGHS_CBOR`.
It returns 0 without syntax errors, 1 with them, and 2 for an input that is not UTF-8.
Both return -1 for an invalid argument and -2 for a Haskell exception, and then write nothing.
Free every output with `peghs_free`, and a grammar with `peghs_grammar_free`.

The library starts the GHC runtime at the first call and never stops it; do not call `hs_init` or `hs_exit`.
It installs no signal handlers.
The runtime has an allocation area of 64 MB (the RTS option `-A64m`), which shortens the time of the garbage collector, and uses the copying GC, the default of GHC; the environment variable `GHCRTS` overrides these options, as `GHCRTS=-A4m` does to use less memory.
Do not select the nonmoving GC with `GHCRTS=--nonmoving-gc` for a library built with GHC 9.10.3, as the released ones are: a bug of its runtime can make the process hang forever.
A grammar may be passed to `peghs_parse` from any number of threads at once, and a process may load any number of grammars.
Do not link the library into a program built with GHC, or use it with another library that contains the GHC runtime: their symbols collide.

## Linking

With the static library, the link needs these C libraries and options.

| OS | Command |
| --- | --- |
| Linux | `cc -I include main.c -no-pie lib/libpeghs.a -lgmp -lffi -lm -lrt -ldl -lpthread` |
| macOS | `cc -I include main.c lib/libpeghs.a -liconv -lffi` |

On Linux, the code of GHC is not position independent, so the program is linked with `-no-pie`.

With the dynamic library, keep the whole of `lib/shared/` in one directory and load `libpeghs` from it: each library looks for the others in its own directory (`$ORIGIN` on Linux, `@loader_path` on macOS).

```sh
cc -I include main.c -L lib/shared -lpeghs -Wl,-rpath,"$PWD/lib/shared"
```

`libgmp` and `libffi` on Linux are not included; install them from the system.
