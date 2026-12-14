#!/bin/sh
# ADR 0136 I2: Peg.Runtime.Entry.parseCborCst, compiled with GHC, gives the
# bytes and the code of PEGHS_CBOR_CST of libpeghs.
#
# Usage: PEG_HS=/path/to/peg-hs GHC=/path/to/ghc scripts/test-entry-parity.sh
#
# For each grammar with %syntax of packages/peg-codegen/test/fixtures and
# packages/peg-clib/test/grammars, the script generates the module with
# peg-hs gen and the binding module with scripts/gen-entry-binding.sh,
# compiles them with the sources of peg-runtime into a program, and runs it
# on the inputs of packages/peg-clib/test/inputs/<grammar>/ and of
# packages/peg-clib/test/inputs/Boundary/ (the empty input and the inputs
# that are not UTF-8). The CBOR and the exit status must be those of
# peg-hs parse --interpret --ignore-predicates --no-ast --format cbor, which
# writes the bytes of PEGHS_CBOR_CST (ADR 0135 I6); libpeghs ignores the
# predicates that the interpreter cannot evaluate, and so does the command.
# For an input that is not UTF-8, which peg-hs parse refuses, the CBOR must
# be the one that libpeghs gives in packages/peg-clib/test/expected/Boundary.tsv
# or <grammar>.tsv, with the code 2.
#
# peg-hs gen defines parseSyntaxRecover only for a grammar with labels, so
# a grammar with %syntax and no labels is skipped, with a line that says so.
set -eu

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

same=0
grammars=0
skipped=0
for g in "$root"/packages/peg-codegen/test/fixtures/*.hpeg "$test_dir"/grammars/*.hpeg; do
  grep -q '^%syntax' "$g" || continue
  name=$(basename "$g" .hpeg)
  dir="$work/$name"
  mkdir -p "$dir"
  if ! "$peg_hs" gen --export parseSyntaxRecover --export nameOfSyntaxKind "$g" -o "$dir/Gen.hs" > /dev/null 2> "$dir/gen.err"; then
    if grep -q parseSyntaxRecover "$dir/gen.err"; then
      echo "skip ADR 0136 I2: $name has no labels, and peg-hs gen defines no parseSyntaxRecover"
      skipped=$((skipped + 1))
    else
      fail "ADR 0136 I2: $name: peg-hs gen failed"
      cat "$dir/gen.err"
    fi
    continue
  fi
  "$root/scripts/gen-entry-binding.sh" "$dir/Gen.hs" > "$dir/PegHsEntry.hs"
  # The objects of peg-runtime are shared; the generated modules have names
  # of their own, and Main and PegHsEntry are compiled again for each.
  if ! "$ghc" --make -O0 -v0 -i"$root/packages/peg-runtime/src" -i"$dir" -outputdir "$work/obj" \
    "$work/Main.hs" "$dir/Gen.hs" "$dir/PegHsEntry.hs" -o "$dir/entry" > "$dir/ghc.log" 2>&1; then
    fail "ADR 0136 I2: $name: the program does not compile"
    head -n 20 "$dir/ghc.log"
    continue
  fi
  grammars=$((grammars + 1))
  expected="$test_dir/expected/$name.tsv"
  for input in "$test_dir/inputs/$name"/* "$test_dir"/inputs/Boundary/*; do
    rel_input=${input#"$root"/}
    status=0
    "$dir/entry" "$input" > "$dir/out.cbor" || status=$?
    rec=$(recorded "$expected" "$rel_input")
    [ -n "$rec" ] || rec=$(recorded "$test_dir/expected/Boundary.tsv" "$rel_input")
    if [ "$(printf '%s' "$rec" | cut -f 1)" = 2 ]; then
      if [ "$status" != 2 ]; then
        fail "ADR 0136 I2: $name $rel_input: the code is $status, not 2"
      elif [ "$(hex "$dir/out.cbor")" != "$(printf '%s' "$rec" | cut -f 2)" ]; then
        fail "ADR 0136 I2: $name $rel_input: the error value differs from that of libpeghs"
      else
        same=$((same + 1))
      fi
      continue
    fi
    cli_status=0
    "$peg_hs" parse --interpret --ignore-predicates --no-ast --format cbor "$g" "$input" > "$dir/cli.cbor" 2> /dev/null || cli_status=$?
    if ! cmp -s "$dir/out.cbor" "$dir/cli.cbor"; then
      fail "ADR 0136 I2: $name $rel_input: the CBOR differs from that of peg-hs parse --interpret --ignore-predicates --no-ast"
    elif [ "$status" != "$cli_status" ]; then
      fail "ADR 0136 I2: $name $rel_input: the code is $status and the exit status of peg-hs parse $cli_status"
    else
      same=$((same + 1))
    fi
  done
done

if [ "$grammars" = 0 ]; then
  fail "ADR 0136 I2: no grammar was compiled"
fi
if [ "$failed" != 0 ]; then
  echo "ADR 0136 I2: FAILED"
  exit 1
fi
echo "ok ADR 0136 I2: $same parses of $grammars grammars give the bytes and the codes of PEGHS_CBOR_CST ($skipped grammars without labels skipped)"
