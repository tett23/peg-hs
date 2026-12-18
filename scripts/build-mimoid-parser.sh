#!/bin/sh
# Compile the parser of a grammar with mimoid into one MCOR (ADR 0136).
#
# Usage: MIMOID_HS=/path/to/mimoid-hs PEG_HS=/path/to/peg-hs \
#          scripts/build-mimoid-parser.sh GRAMMAR.hpeg OUT.mcor
#        scripts/build-mimoid-parser.sh --mimoid-rev
#
# The script generates the module of the grammar with peg-hs gen (only
# parseSyntaxRecover and nameOfSyntaxKind, so the grammar needs %syntax and
# labels), writes the binding module PegHsEntry with
# scripts/gen-entry-binding.sh, whose peghs_parse_cbor_cst gives the value
# and the code of PEGHS_CBOR_CST, and compiles the two with the modules of
# peg-runtime by mimoid-hs --emit mcor. MIMOID_HS is the mimoid-hs of
# languages/haskell of mimoid at mimoid_rev below, the one version that the
# script supports; --mimoid-rev prints it. The sources are copied to one
# directory and given to mimoid-hs by relative paths in a fixed order, so the
# same grammar and the same versions give the same bytes (I3).
#
# Until mimoid can compile peg-runtime and the generated module, the script
# fails at mimoid-hs, with the output of mimoid-hs.
set -eu

mimoid_rev=6d3f431a37ad653933f78350bdb0db87dba81104

if [ $# -eq 1 ] && [ "$1" = --mimoid-rev ]; then
  echo "$mimoid_rev"
  exit 0
fi
if [ $# -ne 2 ]; then
  echo "usage: MIMOID_HS=mimoid-hs PEG_HS=peg-hs $0 GRAMMAR.hpeg OUT.mcor" >&2
  echo "       $0 --mimoid-rev" >&2
  exit 2
fi
grammar=$1
out=$2
root=$(cd "$(dirname "$0")/.." && pwd)
peg_hs=${PEG_HS:-peg-hs}
if [ -z "${MIMOID_HS:-}" ]; then
  echo "$0: set MIMOID_HS to the mimoid-hs of mimoid $mimoid_rev (cargo build --release in languages/haskell)" >&2
  exit 2
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/mimoid-parser.XXXXXX")
trap 'rm -rf "$work"' EXIT

mkdir -p "$work/src"
if ! "$peg_hs" gen --export parseSyntaxRecover --export nameOfSyntaxKind "$grammar" -o "$work/src/Gen.hs" > /dev/null 2> "$work/gen.err"; then
  cat "$work/gen.err" >&2
  echo "$0: peg-hs gen failed for $grammar; the grammar needs %syntax and labels, for parseSyntaxRecover" >&2
  exit 1
fi
"$root/scripts/gen-entry-binding.sh" "$work/src/Gen.hs" > "$work/src/PegHsEntry.hs"
(cd "$root/packages/peg-runtime/src" && find . -name '*.hs' ! -path './Peg/Runtime/Cbor/Direct.hs' | LC_ALL=C sort) > "$work/runtime.txt"
while read -r m; do
  mkdir -p "$work/src/$(dirname "$m")"
  cp "$root/packages/peg-runtime/src/$m" "$work/src/$m"
done < "$work/runtime.txt"

# shellcheck disable=SC2046
if ! (cd "$work/src" && "$MIMOID_HS" Gen.hs PegHsEntry.hs $(sed 's|^\./||' "$work/runtime.txt") --export peghs_parse_cbor_cst -o "$work/out.mcor" --emit mcor) > "$work/mimoid.log" 2>&1; then
  cat "$work/mimoid.log" >&2
  echo "$0: mimoid-hs (mimoid $mimoid_rev) cannot compile the parser of $grammar yet; ADR 0136 lists what mimoid lacks" >&2
  exit 1
fi
cp "$work/out.mcor" "$out"
