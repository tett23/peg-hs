#!/bin/sh
# Make conformance/koka/manifest.tsv with the Koka compiler (ADR 0114, ADR 0118).
#
# usage: make-manifest.sh SRC KOKA [JOBS] > manifest.tsv
#
#   SRC   the root of the koka-lang/koka archive at the commit of SOURCE
#   KOKA  the koka v3.2.9 executable
#   JOBS  the number of shards compiled in parallel (default 1); each shard
#         has its own build directory
#
# Every test/**/*.kk under SRC is a candidate. The script compiles each one
# from SRC with the flags of the upstream test driver (test/Spec.hs), and
# classifies it by the output:
#
#   reject   the output contains "parse error:", "lexical error" or
#            "line must be indented more than the enclosing layout context"
#   accept   the compiler finished, or reported only other errors
#   excluded timeout (exit 124 of timeout) or abnormal end (killed by a
#            signal, exit status 128 or more)
#
# The manifest goes to the standard output, sorted by path. The numbers of
# excluded candidates by reason, and the candidates of test/syntax/wrong/
# classified as accept, go to the standard error. With KOKA_LOG_DIR set, the
# output of the compiler for each candidate is also written to
# KOKA_LOG_DIR/<path>.log.
set -eu

if [ $# -lt 2 ]; then
  echo "usage: $0 SRC KOKA [JOBS] > manifest.tsv" >&2
  exit 2
fi
src=$1
koka=$2
jobs=${3:-1}
timeout_s=${KOKA_TIMEOUT:-600}

case $koka in
  /*) ;;
  *) koka=$(cd "$(dirname "$koka")" && pwd)/$(basename "$koka") ;;
esac

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

cd "$src"
find test -type f -name '*.kk' | LC_ALL=C sort > "$work/candidates"

# Split the candidates into shards, round robin.
awk -v n="$jobs" -v dir="$work" '{ print > (dir "/shard." ((NR - 1) % n)) }' "$work/candidates"

classify() {
  shard=$1
  idx=$2
  while IFS= read -r path; do
    out=$(timeout "$timeout_s" "$koka" -c -v0 --console=raw -itest \
            --buildtag=test --no-buildhash --builddir=".koka/golden$idx" \
            "$path" 2>&1) && status=0 || status=$?
    if [ "$status" -eq 124 ]; then
      result=timeout
    elif [ "$status" -ge 128 ]; then
      result=abnormal
    elif printf '%s\n' "$out" | grep -q -e 'parse error:' -e 'lexical error' \
           -e 'line must be indented more than the enclosing layout context'; then
      result=reject
    else
      result=accept
    fi
    if [ -n "${KOKA_LOG_DIR:-}" ]; then
      mkdir -p "$KOKA_LOG_DIR/$(dirname "$path")"
      printf '%s\n' "$out" > "$KOKA_LOG_DIR/$path.log"
    fi
    printf '%s\t%s\n' "$path" "$result"
  done < "$shard" > "$shard.out"
}

i=0
while [ "$i" -lt "$jobs" ]; do
  if [ -f "$work/shard.$i" ]; then
    classify "$work/shard.$i" "$i" &
  fi
  i=$((i + 1))
done
wait

cat "$work"/shard.*.out | LC_ALL=C sort > "$work/results"

awk -F '\t' '
  $2 == "accept" || $2 == "reject" {
    split($1, parts, "/")
    printf "%s\t%s\t-\t%s\n", $1, $2, parts[2]
  }' "$work/results"

{
  echo "candidates: $(wc -l < "$work/candidates" | tr -d ' ')"
  for reason in timeout abnormal; do
    echo "excluded ($reason): $(awk -F '\t' -v r="$reason" '$2 == r' "$work/results" | wc -l | tr -d ' ')"
  done
  echo "test/syntax/wrong/ classified as accept (check by hand):"
  awk -F '\t' '$2 == "accept" && index($1, "test/syntax/wrong/") == 1 { print "  " $1 }' "$work/results"
} >&2
