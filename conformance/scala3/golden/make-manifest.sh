#!/bin/sh
# Writes conformance/scala3/manifest.tsv from the Scala 3 compiler's tests (ADR 0114, ADR 0116).
#
# usage: make-manifest.sh SRC [OUT]
#
# SRC is the root of the extracted archive of scala/scala3 at the commit of SOURCE.
# OUT defaults to manifest.tsv next to this directory.
# The candidates are the .scala files directly under tests/pos, tests/run and tests/neg.
# Golden.scala parses each with the Scala 3.10.1 compiler and -Ystop-after:parser.
# Needs scala-cli and a JDK. With GOLDEN_RESULTS set, also copies every judgement there.
set -eu

if [ $# -lt 1 ] || [ $# -gt 2 ]; then
  echo "usage: make-manifest.sh SRC [OUT]" >&2
  exit 2
fi

here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$1" && pwd)
out=${2:-$here/../manifest.tsv}
timeout=${GOLDEN_TIMEOUT:-60}

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

(
  cd "$src"
  for group in pos run neg; do
    for f in tests/$group/*.scala; do
      [ -f "$f" ] && printf '%s\n' "$f"
    done
  done
) | LC_ALL=C sort > "$tmp/candidates"

scala-cli run --server=false "$here/Golden.scala" -- "$src" "$timeout" < "$tmp/candidates" > "$tmp/results"

if [ "$(wc -l < "$tmp/candidates")" -ne "$(wc -l < "$tmp/results")" ]; then
  echo "make-manifest.sh: the compiler did not judge every candidate" >&2
  exit 1
fi

if [ -n "${GOLDEN_RESULTS:-}" ]; then
  cp "$tmp/results" "$GOLDEN_RESULTS"
fi

awk -F '\t' '$2 == "accept" || $2 == "reject" {
  split($1, parts, "/")
  printf "%s\t%s\t-\t%s\n", $1, $2, parts[2]
}' "$tmp/results" | LC_ALL=C sort > "$out"

echo "candidates: $(wc -l < "$tmp/candidates" | tr -d ' ')"
echo "manifest: $(wc -l < "$out" | tr -d ' ') (accept $(awk -F '\t' '$2 == "accept"' "$out" | wc -l | tr -d ' '), reject $(awk -F '\t' '$2 == "reject"' "$out" | wc -l | tr -d ' '))"
echo "excluded by reason:"
awk -F '\t' '$2 == "exclude" { n[$3]++ } END { for (r in n) printf "  %s\t%d\n", r, n[r] }' "$tmp/results" | LC_ALL=C sort
