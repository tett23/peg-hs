#!/bin/sh
# The tests of libpeghs (ADR 0113): the C programs of packages/peg-clib/test
# linked with the library of scripts/build-peghs.sh.
#
# Usage: PEG_HS=/path/to/peg-hs GHC=/path/to/ghc scripts/test-peghs.sh LIBPEGHS static|shared
#
# LIBPEGHS is the directory that scripts/build-peghs.sh made. With static,
# the programs link lib/libpeghs.a; with shared, they link lib/shared/ and
# find it by their rpath. GHC is the ghc that built the library (default:
# ghc), whose headers of the RTS rts.c includes.
#
# T3: check.c checks the boundary inputs, the invalid arguments, the
# requests, the threads and the handler of SIGINT, and writes the requests
# that peghs_grammar_load rejects with their diagnostics, which must be
# those of packages/peg-clib/test/expected/load. peghs_version must be the
# version of peg-hs --version.
#
# T2: run.c parses each input of packages/peg-clib/test/inputs/<grammar>/
# with the grammar, into JSON and CBOR, and they must be what
# peg-hs parse --interpret --ignore-predicates writes for the input, with
# the same exit status; an input that is not UTF-8 gives 2. The grammars are
# those of packages/peg-codegen/test/fixtures (from the start rule),
# packages/peg-codegen/test/random/Differential.txt (from the start rule and
# each rule of %entry) and packages/peg-clib/test/grammars. The results must
# be those of packages/peg-clib/test/expected/<grammar>.tsv, which the Deno
# tests of the wasm compare with (T4); UPDATE=1 writes them instead.
#
# ADR 0135: run.c also parses each input into PEGHS_JSON_CST and
# PEGHS_CBOR_CST, which must give the codes of JSON and CBOR and their values
# with the ast null (I1 to I4), and the bytes that peg-hs parse --interpret
# --ignore-predicates --no-ast writes, with the same exit status (I6); check.c passes the formats 4 and -1 (I5); and
# rts.c, run without GHCRTS, checks that the allocation area is 64 MiB (A2).
#
# ADR 0158: rts.c also checks that libpeghs starts the copying GC by default
# (I1), that GHCRTS overrides the area and selects the nonmoving GC (I2), and
# that libpeghs keeps the runtime that the host has started (I3).
set -eu

if [ $# -ne 2 ]; then
  echo "usage: PEG_HS=peg-hs $0 LIBPEGHS static|shared" >&2
  exit 2
fi
lib=$(cd "$1" && pwd)
mode=$2
root=$(cd "$(dirname "$0")/.." && pwd)
peg_hs=${PEG_HS:-peg-hs}
ghc=${GHC:-ghc}
cc=${CC:-cc}
test_dir="$root/packages/peg-clib/test"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

case "$mode:$(uname -s)" in
  static:Darwin) link="$lib/lib/libpeghs.a -liconv -lffi -lpthread" ;;
  static:*) link="-no-pie $lib/lib/libpeghs.a -lgmp -lffi -lm -lrt -ldl -lpthread" ;;
  shared:*) link="-L$lib/lib/shared -lpeghs -lpthread -Wl,-rpath,$lib/lib/shared" ;;
  *)
    echo "$0: static or shared, not $mode" >&2
    exit 2
    ;;
esac
for p in run check; do
  # shellcheck disable=SC2086
  "$cc" -O1 -Wall -Wextra -Werror -I"$lib/include" "$test_dir/$p.c" $link -o "$work/peghs-$p"
done
# rts.c reads RtsFlags, of the RTS: the headers of the ghc, and with the
# dynamic library, the library of the RTS next to libpeghs.
rts_h=$(find "$("$ghc" --print-libdir)/.." -name Rts.h -path '*/rts*/include/*' | head -n 1)
if [ -z "$rts_h" ]; then
  echo "$0: no Rts.h of $ghc" >&2
  exit 1
fi
rts_link=$link
if [ "$mode" = shared ]; then
  rts_lib=$(find "$lib/lib/shared" -name 'libHSrts*_thr*' | head -n 1)
  if [ -z "$rts_lib" ]; then
    echo "$0: no threaded RTS in $lib/lib/shared" >&2
    exit 1
  fi
  rts_link="$link $rts_lib"
fi
# With the dynamic library, rts.c is compiled with -fPIC, so that it reads
# RtsFlags through the GOT. Otherwise the executable, as a PIE on Linux,
# gets a copy of RtsFlags by a copy relocation, which the RTS, linked with
# -Bsymbolic, never writes, and reads 0.
rts_cflags=
if [ "$mode" = shared ]; then
  rts_cflags=-fPIC
fi
# shellcheck disable=SC2086
"$cc" -O1 -Wall -Wextra -Werror $rts_cflags -I"$lib/include" -I"$(dirname "$rts_h")" "$test_dir/rts.c" $rts_link -o "$work/peghs-rts"

failed=0
fail() {
  echo "FAIL $*"
  failed=1
}

# T3.
mkdir -p "$work/load"
"$work/peghs-check" boundary "$root" "$work/load" || failed=1
"$work/peghs-check" threads || failed=1
"$work/peghs-check" sigint || failed=1
if [ "${UPDATE:-}" = 1 ]; then
  rm -rf "$test_dir/expected/load"
  cp -R "$work/load" "$test_dir/expected/load"
elif diff -r "$test_dir/expected/load" "$work/load"; then
  echo "ok I7: the rejected requests and their diagnostics are those of expected/load"
else
  fail "I7: the rejected requests differ from expected/load"
fi
echo "ADR 0158 I1, A1: libpeghs starts the copying GC by default"
env -u GHCRTS "$work/peghs-rts" 64 0 || failed=1
echo "ADR 0158 I2: GHCRTS overrides the allocation area"
GHCRTS=-A16m "$work/peghs-rts" 16 0 || failed=1
# The input is a byte, so the large stack that can hang the nonmoving GC of
# GHC 9.10.3 does not occur.
echo "ADR 0158 I2: GHCRTS selects the nonmoving GC"
GHCRTS=--nonmoving-gc "$work/peghs-rts" 64 1 || failed=1
# 4 MiB is the default allocation area of GHC, not of libpeghs.
echo "ADR 0158 I3: libpeghs keeps the runtime that the host has started"
env -u GHCRTS "$work/peghs-rts" 4 0 host || failed=1
version=$("$work/peghs-check" version)
expected_version=$("$peg_hs" --version | sed 's/^peg-hs /peghs /')
if [ "$version" = "$expected_version" ]; then
  echo "ok peghs_version is $version"
else
  fail "peghs_version is $version, not $expected_version"
fi

# T2. One line per input: the paths of the grammar and the input from the
# root, the entry, the code, the JSON and the CBOR in hex.
compare() {
  grammar=$1
  name=$2
  shift 2
  inputs="$test_dir/inputs/$name"
  if [ ! -d "$inputs" ]; then
    fail "T2: no inputs for $name"
    return
  fi
  : > "$work/$name.tsv"
  for entry in "$@"; do
    for input in "$inputs"/*; do
      rel_input=${input#"$root"/}
      if ! codes=$("$work/peghs-run" "$grammar" "$entry" "$input" "$work/out.json" "$work/out.cbor" "$work/out-cst.json" "$work/out-cst.cbor"); then
        fail "T2: $name $entry: the grammar is not loaded, or peghs_parse gives a negative code"
        return
      fi
      json_code=$(echo "$codes" | cut -d ' ' -f 1)
      cbor_code=$(echo "$codes" | cut -d ' ' -f 2)
      cst_result=$(echo "$codes" | cut -d ' ' -f 3)
      if [ "$cst_result" = same ]; then
        cst_same=$((cst_same + 1))
      else
        fail "ADR 0135 I1, I2, I3, I4: $name $entry $rel_input: $cst_result"
      fi
      if [ "$json_code" != "$cbor_code" ]; then
        fail "I3: $name $entry $rel_input: the codes of JSON and CBOR are $json_code and $cbor_code"
      fi
      if [ "$json_code" != 2 ]; then
        entry_args=""
        if [ "$entry" != - ]; then entry_args="--entry $entry"; fi
        status=0
        # shellcheck disable=SC2086
        "$peg_hs" parse --interpret --ignore-predicates --format json $entry_args "$grammar" "$input" > "$work/cli.json" 2> /dev/null || status=$?
        # shellcheck disable=SC2086
        "$peg_hs" parse --interpret --ignore-predicates --format cbor $entry_args "$grammar" "$input" > "$work/cli.cbor" 2> /dev/null || true
        printf '\n' >> "$work/out.json"
        cmp -s "$work/out.json" "$work/cli.json" || fail "I1: $name $entry $rel_input: the JSON differs"
        cmp -s "$work/out.cbor" "$work/cli.cbor" || fail "I2: $name $entry $rel_input: the CBOR differs"
        [ "$status" = "$json_code" ] || fail "I3: $name $entry $rel_input: the code is $json_code and the exit status $status"
        status=0
        # shellcheck disable=SC2086
        "$peg_hs" parse --interpret --ignore-predicates --no-ast --format json $entry_args "$grammar" "$input" > "$work/cli-cst.json" 2> /dev/null || status=$?
        # shellcheck disable=SC2086
        "$peg_hs" parse --interpret --ignore-predicates --no-ast --format cbor $entry_args "$grammar" "$input" > "$work/cli-cst.cbor" 2> /dev/null || true
        printf '\n' >> "$work/out-cst.json"
        if ! cmp -s "$work/out-cst.json" "$work/cli-cst.json"; then
          fail "ADR 0135 I6: $name $entry $rel_input: the JSON of --no-ast differs"
        elif ! cmp -s "$work/out-cst.cbor" "$work/cli-cst.cbor"; then
          fail "ADR 0135 I6: $name $entry $rel_input: the CBOR of --no-ast differs"
        elif [ "$status" != "$json_code" ]; then
          fail "ADR 0135 I6: $name $entry $rel_input: the code is $json_code and the exit status of --no-ast $status"
        else
          cli_same=$((cli_same + 1))
        fi
      fi
      # The JSON without a newline at the end.
      json=$(cat "$work/out.json")
      cbor=$(od -An -v -tx1 "$work/out.cbor" | tr -d ' \n')
      printf '%s\t%s\t%s\t%s\t%s\t%s\n' "${grammar#"$root"/}" "$entry" "$rel_input" "$json_code" "$json" "$cbor" >> "$work/$name.tsv"
    done
  done
  expected="$test_dir/expected/$name.tsv"
  if [ "${UPDATE:-}" = 1 ]; then
    cp "$work/$name.tsv" "$expected"
  elif cmp -s "$work/$name.tsv" "$expected"; then
    echo "ok T2: $name, $(wc -l < "$expected" | tr -d ' ') results as expected/$name.tsv"
  else
    fail "T4: the results of $name differ from expected/$name.tsv"
    diff "$expected" "$work/$name.tsv" | head -n 5 || true
  fi
}

cst_same=0
cli_same=0
for g in "$root"/packages/peg-codegen/test/fixtures/*.hpeg "$test_dir"/grammars/*.hpeg; do
  name=$(basename "$g" .hpeg)
  compare "$g" "$name" -
done
differential="$root/packages/peg-codegen/test/random/Differential.txt"
# shellcheck disable=SC2046
compare "$differential" Differential - $(sed -n 's/^%entry //p' "$differential")
echo "ok ADR 0135 I1, I2, I3, I4: the CST formats of $cst_same parses give the codes and the values of JSON and CBOR with the ast null"
echo "ok ADR 0135 I6: the CST formats of $cli_same parses are the bytes of peg-hs parse --interpret --ignore-predicates --no-ast"

if [ "$failed" != 0 ]; then
  echo "libpeghs ($mode): FAILED"
  exit 1
fi
echo "libpeghs ($mode): all passed"
