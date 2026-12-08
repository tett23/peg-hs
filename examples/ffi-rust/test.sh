#!/bin/sh
# Builds the example of a C library of a grammar linked into Rust (ADR
# 0111), and checks that it writes the CBOR of peg-hs parse --format cbor.
#
#   examples/ffi-rust/test.sh
#
# PEG_HS names peg-hs (default: peg-hs on PATH), and GHC the ghc that builds
# the library (default: ghc-9.10.3). peg-hs parse compiles with the ghc on
# PATH. cargo builds into examples/ffi-rust/target.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
peg_hs=${PEG_HS:-peg-hs}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here"

failures=0
pass() { echo "ok: $1"; }
fail() {
  echo "FAIL: $1"
  failures=$((failures + 1))
}

if PEG_HS=$peg_hs cargo build --quiet > "$work/build.log" 2>&1; then
  pass "cargo build"
else
  cat "$work/build.log"
  fail "cargo build"
  exit 1
fi
exe=$here/target/debug/calc-ffi

# Compares the output of the example and of peg-hs parse --format cbor on
# the file given.
same() {
  name=$1
  file=$2
  set +e
  "$exe" "$file" > "$work/ffi.cbor"
  ffi=$?
  "$peg_hs" parse --format cbor grammar/Calc.hpeg "$file" > "$work/parse.cbor" 2> "$work/parse.err"
  parse=$?
  set -e
  if [ "$ffi" -ne 0 ]; then
    fail "$name: the example exited with $ffi"
  elif [ "$parse" -gt 1 ] || [ ! -s "$work/parse.cbor" ]; then
    cat "$work/parse.err"
    fail "$name: peg-hs parse exited with $parse"
  elif cmp -s "$work/ffi.cbor" "$work/parse.cbor"; then
    pass "$name: the same CBOR as peg-hs parse ($(wc -c < "$work/ffi.cbor" | tr -d ' ') bytes)"
  else
    fail "$name: the CBOR differs from that of peg-hs parse"
  fi
}

printf '1 + 2' > "$work/accepted.txt"
same "an accepted input" "$work/accepted.txt"
printf '1 + x' > "$work/error.txt"
same "a syntax error" "$work/error.txt"
: > "$work/empty.txt"
same "the empty input" "$work/empty.txt"
printf '\357\273\2771 + 2' > "$work/bom.txt"
same "a byte order mark" "$work/bom.txt"
printf '12 + 345 + 6' > "$work/longer.txt"
same "a longer input" "$work/longer.txt"

printf '1\377' > "$work/invalid.txt"
set +e
"$exe" "$work/invalid.txt" > "$work/ffi.cbor" 2> "$work/ffi.err"
code=$?
set -e
if [ "$code" -eq 1 ] && [ ! -s "$work/ffi.cbor" ] && grep -q 'offset 1$' "$work/ffi.err"; then
  pass "an input that is not UTF-8 returns 1, at offset 1"
else
  fail "an input that is not UTF-8 exited with $code"
fi

if [ "$failures" -ne 0 ]; then
  echo "$failures failed"
  exit 1
fi
echo "all passed"
