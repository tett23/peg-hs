#!/bin/sh
# ADR 0136 I3: scripts/build-mimoid-parser.sh gives the same bytes for the
# same grammar and the same versions.
#
# Usage: MIMOID_HS=/path/to/mimoid-hs PEG_HS=/path/to/peg-hs \
#          scripts/test-mimoid-reproducible.sh GRAMMAR.hpeg...
#
# The script builds the MCOR of each grammar twice and compares the two. It
# fails when a build fails, which it does until mimoid can compile the
# parser.
set -eu

if [ $# -eq 0 ]; then
  echo "usage: MIMOID_HS=mimoid-hs PEG_HS=peg-hs $0 GRAMMAR.hpeg..." >&2
  exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/mimoid-reproducible.XXXXXX")
trap 'rm -rf "$work"' EXIT

failed=0
for g in "$@"; do
  name=$(basename "$g" .hpeg)
  if ! "$root/scripts/build-mimoid-parser.sh" "$g" "$work/$name.1.mcor" || ! "$root/scripts/build-mimoid-parser.sh" "$g" "$work/$name.2.mcor"; then
    echo "FAIL ADR 0136 I3: $name: the MCOR is not built"
    failed=1
  elif cmp -s "$work/$name.1.mcor" "$work/$name.2.mcor"; then
    echo "ok ADR 0136 I3: $name: two builds give the same $(wc -c < "$work/$name.1.mcor" | tr -d ' ') bytes"
  else
    echo "FAIL ADR 0136 I3: $name: two builds give different bytes"
    failed=1
  fi
done
exit "$failed"
