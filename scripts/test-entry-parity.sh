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
    cp "$work/Main.hs" "$dir/Gen.hs" "$dir/PegHsEntry.hs" "$dir/src/"
    # shellcheck disable=SC2046
    (cd "$dir/src" && "$MIMOID_HS" Main.hs PegHsEntry.hs Gen.hs $(find Peg -name '*.hs' ! -path 'Peg/Runtime/Cbor/Direct.hs' | LC_ALL=C sort) -o "$dir/entry" --emit exe)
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
