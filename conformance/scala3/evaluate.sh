#!/bin/sh
# Parses every input of manifest.tsv with Scala3.hpeg and compares the exit codes with the
# expectations. A stopgap for the Scala 3 grammar until scripts/conformance-languages.sh
# (ADR 0114) exists.
#
# usage: evaluate.sh PEG_HS SRC OUT_DIR [JOBS]
#
# SRC is the root of the extracted archive of SOURCE. Writes OUT_DIR/codes.tsv
# (code, path, expectation, group), OUT_DIR/summary.txt, and OUT_DIR/expected.tsv: for the
# accept inputs that returned 1, the expected set of the first syntax error and an example.
set -eu

if [ $# -lt 3 ] || [ $# -gt 4 ]; then
  echo "usage: evaluate.sh PEG_HS SRC OUT_DIR [JOBS]" >&2
  exit 2
fi

here=$(cd "$(dirname "$0")" && pwd)
peghs=$1
src=$(cd "$2" && pwd)
out=$3
jobs=${4:-2}
mkdir -p "$out"
grammar=$here/Scala3.hpeg

# The grammar loads without warnings.
: > "$out/empty.scala"
"$peghs" parse --interpret --ignore-predicates "$grammar" "$out/empty.scala" > /dev/null 2> "$out/load.txt"
if [ -s "$out/load.txt" ]; then
  cat "$out/load.txt" >&2
  exit 1
fi

export PEGHS="$peghs" GRAMMAR="$grammar"
cut -f1 "$here/manifest.tsv" | (cd "$src" && xargs -P "$jobs" -n 20 sh -c '
  for f in "$@"; do
    timeout 120 "$PEGHS" parse --interpret --format json "$GRAMMAR" "$f" > /dev/null 2>&1 && c=0 || c=$?
    printf "%s\t%s\n" "$c" "$f"
  done' sh) > "$out/raw.tsv"

awk -F '\t' 'NR == FNR { c[$2] = $1; next } { printf "%s\t%s\t%s\t%s\n", c[$1], $1, $2, $4 }' \
  "$out/raw.tsv" "$here/manifest.tsv" > "$out/codes.tsv"

awk -F '\t' '
  { g[$4] = 1
    if ($3 == "accept") { a[$4]++; if ($1 == 0) ao[$4]++ } else { r[$4]++; if ($1 == 1) ro[$4]++ }
    if ($1 != 0 && $1 != 1) other++ }
  END {
    for (k in g) {
      printf "%s\taccept %d/%d (%.1f%%)\treject %d/%d (%.1f%%)\n", k, ao[k], a[k], a[k] ? 100 * ao[k] / a[k] : 0, ro[k], r[k], r[k] ? 100 * ro[k] / r[k] : 0
      ta += a[k]; tao += ao[k]; tr += r[k]; tro += ro[k]
    }
    printf "all\taccept %d/%d (%.1f%%)\treject %d/%d (%.1f%%)\n", tao, ta, ta ? 100 * tao / ta : 0, tro, tr, tr ? 100 * tro / tr : 0
    printf "other exit codes\t%d\n", other
  }' "$out/codes.tsv" | sort > "$out/summary.txt"

awk -F '\t' '$3 == "accept" && $1 == 1 { print $2 }' "$out/codes.tsv" | (cd "$src" && while read -r f; do
  e=$(timeout 120 "$PEGHS" parse --interpret --format json "$GRAMMAR" "$f" 2> /dev/null \
    | jq -r '[.errors[0].expected[]?.text] | join(" ")' 2> /dev/null || true)
  printf "%s\t%s\n" "$e" "$f"
done) | awk -F '\t' '{ n[$1]++; if (!($1 in ex)) ex[$1] = $2 } END { for (k in n) printf "%d\t%s\t%s\n", n[k], ex[k], k }' \
  | sort -rn > "$out/expected.tsv"

cat "$out/summary.txt"
head -n 10 "$out/expected.tsv"
