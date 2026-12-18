#!/bin/sh
# The parity of Peg.Runtime.Entry.parseCborCst with PEGHS_CBOR_CST of
# libpeghs (ADR 0136): compiled with GHC (I2), or with mimoid (I1).
#
# Usage: PEG_HS=/path/to/peg-hs GHC=/path/to/ghc scripts/test-entry-parity.sh [GRAMMAR INPUTS]...
#        PEG_HS=/path/to/peg-hs MIMOID_HS=/path/to/mimoid-hs scripts/test-entry-parity.sh --mimoid [GRAMMAR INPUTS]...
#
# For each grammar, the script generates the module with peg-hs gen and the
# binding module with scripts/gen-entry-binding.sh, compiles them with the
# sources of peg-runtime and a Main that prints the CBOR of
# peghs_parse_cbor_cst for a file and exits with its code, with GHC, or with
# --mimoid by the mimoid-hs of scripts/build-mimoid-parser.sh --mimoid-rev
# (--emit exe), and runs the program on each file of the directory INPUTS
# and of packages/peg-clib/test/inputs/Boundary/ (the empty input and the
# inputs that are not UTF-8). The CBOR and the exit status must be those of
# peg-hs parse --interpret --ignore-predicates --no-ast --format cbor, which
# writes the bytes of PEGHS_CBOR_CST and exits with its code (ADR 0135 I6);
# libpeghs ignores the predicates that the interpreter cannot evaluate, and
# so does the command. For an input that is not UTF-8, which peg-hs parse
# refuses, the CBOR must be the one that libpeghs gives in
# packages/peg-clib/test/expected/Boundary.tsv or <grammar>.tsv, with the
# code 2.
#
# Without GRAMMAR and INPUTS, the grammars are those with %syntax of
# packages/peg-codegen/test/fixtures and packages/peg-clib/test/grammars,
# with packages/peg-clib/test/inputs/<grammar>/. peg-hs gen defines
# parseSyntaxRecover only for a grammar with labels, so of these a grammar
# with %syntax and no labels is skipped, with a line that says so; a
# grammar given without labels fails.
set -eu

invariant=I2
if [ "${1:-}" = --mimoid ]; then
  invariant=I1
  shift
  if [ -z "${MIMOID_HS:-}" ]; then
    echo "$0: set MIMOID_HS to the mimoid-hs of mimoid $("$(dirname "$0")/build-mimoid-parser.sh" --mimoid-rev)" >&2
    exit 2
  fi
fi
if [ $(($# % 2)) -ne 0 ]; then
  echo "usage: $0 [--mimoid] [GRAMMAR INPUTS]..." >&2
  exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
peg_hs=${PEG_HS:-peg-hs}
ghc=${GHC:-ghc}
test_dir="$root/packages/peg-clib/test"
work=$(mktemp -d "${TMPDIR:-/tmp}/entry-parity.XXXXXX")
trap 'rm -rf "$work"' EXIT

failed=0
fail() {
  echo "FAIL $*"
  failed=1
}

# The C host driver that calls peghs_parse_cbor_cst in a mimoid staticlib (I1).
cat > "$work/driver.c" << 'EOF'
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define TAG_BYTEARRAY 0x42415252u
#define TAG_THUNK 0x54484e4bu

extern void *__mimoid_alloc(int64_t size);
extern void __mimoid_drop(uint64_t val);
extern uint64_t peghs_parse_cbor_cst(uint64_t input);

static uint64_t unwrap_thunk(uint64_t v) {
  while (v > 0xfffu && (v & 7u) == 0) {
    const uint32_t *h = (const uint32_t *)(uintptr_t)v;
    if (h[1] != TAG_THUNK) break;
    if (h[2] != 2u) {
      fprintf(stderr, "unforced thunk: state=%u\n", h[2]);
      return 0;
    }
    v = ((const uint64_t *)(uintptr_t)v)[3];
  }
  return v;
}

typedef struct {
  const char *path;
  int exit_code;
} DriverArgs;

static void *run_parser(void *arg) {
  DriverArgs *da = (DriverArgs *)arg;
  FILE *f = fopen(da->path, "rb");
  if (!f) {
    perror(da->path);
    da->exit_code = 66;
    return NULL;
  }
  if (fseek(f, 0, SEEK_END) != 0) {
    fclose(f);
    da->exit_code = 74;
    return NULL;
  }
  long fsize = ftell(f);
  if (fsize < 0) {
    fclose(f);
    da->exit_code = 74;
    return NULL;
  }
  rewind(f);
  size_t len = (size_t)fsize;
  size_t aligned = (len + 7u) & ~(size_t)7u;
  uint8_t *ptr = (uint8_t *)__mimoid_alloc((int64_t)(16u + aligned));
  if (!ptr) {
    fclose(f);
    da->exit_code = 71;
    return NULL;
  }
  uint32_t *hdr = (uint32_t *)ptr;
  hdr[0] = 1u;
  hdr[1] = TAG_BYTEARRAY;
  hdr[2] = (uint32_t)len;
  hdr[3] = 0u;
  if (len > 0 && fread(ptr + 16, 1, len, f) != len) {
    fclose(f);
    da->exit_code = 74;
    return NULL;
  }
  fclose(f);

  uint64_t tup = unwrap_thunk(peghs_parse_cbor_cst((uint64_t)(uintptr_t)ptr));
  if (tup == 0 || (tup & 7u) != 0) {
    fprintf(stderr, "invalid tuple pointer: 0x%llx\n", (unsigned long long)tup);
    da->exit_code = 70;
    return NULL;
  }
  const uint32_t *th = (const uint32_t *)(uintptr_t)tup;
  if (th[2] != 2u) {
    fprintf(stderr, "unexpected tuple arity: %u\n", th[2]);
    __mimoid_drop(tup);
    da->exit_code = 70;
    return NULL;
  }
  const uint64_t *fields = (const uint64_t *)(uintptr_t)tup;
  uint64_t raw_code = unwrap_thunk(fields[2]);
  int64_t code;
  if (raw_code & 1u) {
    code = (int64_t)raw_code >> 1;
  } else if (raw_code > 0xfffu && (raw_code & 7u) == 0) {
    code = ((const int64_t *)(uintptr_t)raw_code)[2];
  } else {
    code = (int64_t)raw_code;
  }
  uint64_t bp = unwrap_thunk(fields[3]);
  if (bp == 0 || (bp & 7u) != 0) {
    fprintf(stderr, "invalid ByteString pointer: 0x%llx\n", (unsigned long long)bp);
    __mimoid_drop(tup);
    da->exit_code = 70;
    return NULL;
  }
  const uint32_t *bh = (const uint32_t *)(uintptr_t)bp;
  if (bh[1] != TAG_BYTEARRAY) {
    fprintf(stderr, "unexpected ByteString tag: 0x%x\n", bh[1]);
    __mimoid_drop(tup);
    da->exit_code = 70;
    return NULL;
  }
  uint32_t blen = bh[2];
  const uint8_t *payload = (const uint8_t *)(uintptr_t)bp + 16;
  if (blen > 0 && fwrite(payload, 1, blen, stdout) != blen) {
    __mimoid_drop(tup);
    da->exit_code = 74;
    return NULL;
  }
  __mimoid_drop(tup);
  da->exit_code = (int)code;
  return NULL;
}

int main(int argc, char **argv) {
  if (argc != 2) {
    return 64;
  }
  DriverArgs da = { argv[1], 70 };
  pthread_t th;
  pthread_attr_t attr;
  pthread_attr_init(&attr);
  pthread_attr_setstacksize(&attr, 64u * 1024u * 1024u);
  if (pthread_create(&th, &attr, run_parser, &da) != 0) {
    pthread_attr_destroy(&attr);
    return 71;
  }
  pthread_join(th, NULL);
  pthread_attr_destroy(&attr);
  return da.exit_code;
}
EOF

# The program that prints the CBOR of peghs_parse_cbor_cst for a file and
# exits with its code.
cat > "$work/Main.hs" << 'EOF'
module Main (main) where

import qualified Data.ByteString as BS
import PegHsEntry (peghs_parse_cbor_cst)
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)

main :: IO ()
main = do
  args <- getArgs
  case args of
    [path] -> do
      (code, out) <- peghs_parse_cbor_cst <$> BS.readFile path
      BS.putStr out
      exitWith (if code == 0 then ExitSuccess else ExitFailure code)
    _ -> exitWith (ExitFailure 64)
EOF

hex() {
  od -An -v -tx1 "$1" | tr -d ' \n'
}

# The code and the CBOR in hex that libpeghs gave for an input, from a file
# of packages/peg-clib/test/expected, or nothing.
recorded() {
  awk -F '\t' -v input="$2" '$2 == "-" && $3 == input { print $4 "\t" $6; exit }' "$1"
}

# Compile the program of a grammar in $dir: Gen.hs and PegHsEntry.hs are
# there.
compile() {
  if [ "$invariant" = I1 ]; then
    # Relative paths in a fixed order, as scripts/build-mimoid-parser.sh.
    rm -rf "$dir/src"
    mkdir -p "$dir/src"
    cp -R "$root/packages/peg-runtime/src/." "$dir/src/"
    rm -f "$dir/src/Peg/Runtime/Cbor/Direct.hs"
    cp "$dir/Gen.hs" "$dir/PegHsEntry.hs" "$dir/src/"
    # shellcheck disable=SC2046
    (cd "$dir/src" && "$MIMOID_HS" Gen.hs PegHsEntry.hs $(find Peg -name '*.hs' ! -path 'Peg/Runtime/Cbor/Direct.hs' | LC_ALL=C sort) --export peghs_parse_cbor_cst -o "$dir/libparser.a" --emit staticlib) && \
      "${CC:-cc}" -O2 "$work/driver.c" "$dir/libparser.a" -lm -lpthread -o "$dir/entry"
  else
    # The objects of peg-runtime are shared; the generated modules have
    # names of their own, and Main and PegHsEntry are compiled again for each.
    "$ghc" --make -O0 -v0 -i"$root/packages/peg-runtime/src" -i"$dir" -outputdir "$work/obj" \
      "$work/Main.hs" "$dir/Gen.hs" "$dir/PegHsEntry.hs" -o "$dir/entry"
  fi
}

if [ $# -eq 0 ]; then
  for g in "$root"/packages/peg-codegen/test/fixtures/*.hpeg "$test_dir"/grammars/*.hpeg; do
    if grep -q '^%syntax' "$g"; then
      set -- "$@" "$g" "$test_dir/inputs/$(basename "$g" .hpeg)"
    fi
  done
  given=false
else
  given=true
fi

same=0
grammars=0
skipped=0
while [ $# -gt 0 ]; do
  g=$1
  inputs=$2
  shift 2
  name=$(basename "$g" .hpeg)
  dir="$work/$name"
  mkdir -p "$dir"
  if ! "$peg_hs" gen --export parseSyntaxRecover --export nameOfSyntaxKind "$g" -o "$dir/Gen.hs" > /dev/null 2> "$dir/gen.err"; then
    if [ "$given" = false ] && grep -q parseSyntaxRecover "$dir/gen.err"; then
      echo "skip ADR 0137 I1: $name has no labels, and peg-hs gen defines no parseSyntaxRecover"
      skipped=$((skipped + 1))
      [ -n "${unlabelled:-}" ] || unlabelled=$g
    else
      fail "ADR 0136 $invariant: $name: peg-hs gen failed"
      cat "$dir/gen.err"
    fi
    continue
  fi
  "$root/scripts/gen-entry-binding.sh" "$dir/Gen.hs" > "$dir/PegHsEntry.hs"
  if ! compile > "$dir/compile.log" 2>&1; then
    fail "ADR 0136 $invariant: $name: the program does not compile"
    head -n 20 "$dir/compile.log"
    continue
  fi
  grammars=$((grammars + 1))
  expected="$test_dir/expected/$name.tsv"
  for input in "$inputs"/* "$test_dir"/inputs/Boundary/*; do
    rel_input=${input#"$root"/}
    status=0
    "$dir/entry" "$input" > "$dir/out.cbor" || status=$?
    rec=""
    [ ! -f "$expected" ] || rec=$(recorded "$expected" "$rel_input")
    [ -n "$rec" ] || rec=$(recorded "$test_dir/expected/Boundary.tsv" "$rel_input")
    if [ "$(printf '%s' "$rec" | cut -f 1)" = 2 ]; then
      if [ "$status" != 2 ]; then
        fail "ADR 0136 $invariant: $name $rel_input: the code is $status, not 2"
      elif [ "$(hex "$dir/out.cbor")" != "$(printf '%s' "$rec" | cut -f 2)" ]; then
        fail "ADR 0136 $invariant: $name $rel_input: the error value differs from that of libpeghs"
      else
        same=$((same + 1))
      fi
      continue
    fi
    cli_status=0
    "$peg_hs" parse --interpret --ignore-predicates --no-ast --format cbor "$g" "$input" > "$dir/cli.cbor" 2> /dev/null || cli_status=$?
    if ! cmp -s "$dir/out.cbor" "$dir/cli.cbor"; then
      fail "ADR 0136 $invariant: $name $rel_input: the CBOR differs from that of peg-hs parse --interpret --ignore-predicates --no-ast"
    elif [ "$status" != "$cli_status" ]; then
      fail "ADR 0136 $invariant: $name $rel_input: the code is $status and the exit status of peg-hs parse $cli_status"
    else
      same=$((same + 1))
    fi
  done
done

if [ "$grammars" = 0 ]; then
  fail "ADR 0136 $invariant: no grammar was compiled"
fi
# ADR 0137 I2: build-mimoid-parser.sh refuses a grammar without labels,
# before it runs mimoid-hs.
if [ -n "${unlabelled:-}" ]; then
  if MIMOID_HS=false PEG_HS=$peg_hs "$root/scripts/build-mimoid-parser.sh" "$unlabelled" "$work/unlabelled.mcor" > /dev/null 2> "$work/unlabelled.err"; then
    fail "ADR 0137 I2: build-mimoid-parser.sh accepted $(basename "$unlabelled" .hpeg), which has no labels"
  elif ! grep -q 'needs %syntax and labels' "$work/unlabelled.err"; then
    fail "ADR 0137 I2: build-mimoid-parser.sh did not say that $(basename "$unlabelled" .hpeg) needs labels"
    cat "$work/unlabelled.err"
  else
    echo "ok ADR 0137 I2: build-mimoid-parser.sh refuses $(basename "$unlabelled" .hpeg), which has no labels"
  fi
fi
if [ "$failed" != 0 ]; then
  echo "ADR 0136 $invariant: FAILED"
  exit 1
fi
echo "ok ADR 0136 $invariant: $same parses of $grammars grammars give the bytes and the codes of PEGHS_CBOR_CST ($skipped grammars without labels skipped)"
