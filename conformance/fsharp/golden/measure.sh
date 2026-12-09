#!/usr/bin/env bash
# Parses every input of manifest.tsv with the grammar on the interpreter and
# writes one line per input: <exit status> TAB <path> TAB <expect> TAB <first
# expected set, for the accept inputs that returned 1>. An interim stand-in for
# scripts/conformance-languages.sh of ADR 0114, used while that script is not
# on main.
#
# Usage: measure.sh PEG_HS SRC OUT [JOBS]
set -eu

peg=$1
src=$2
out=$3
jobs=${4:-4}
here=$(cd "$(dirname "$0")/.." && pwd)

one() {
  peg=$1 src=$2 grammar=$3 path=$4 expect=$5 entry=$6
  if [ "$entry" = "-" ]; then set --; else set -- --entry "$entry"; fi
  json=$(ulimit -v 3000000; timeout 120 "$peg" parse --interpret --format json "$@" "$grammar" "$src/$path" 2>/dev/null) && rc=0 || rc=$?
  set=-
  if [ "$rc" = 1 ] && [ "$expect" = accept ]; then
    set=$(printf '%s' "$json" | jq -r '[.errors[0].expected[]?.text] | join(" ")' 2>/dev/null || echo -)
  fi
  printf '%s\t%s\t%s\t%s\n' "$rc" "$path" "$expect" "$set"
}
export -f one

cut -f1-3 "$here/manifest.tsv" |
  while IFS="$(printf '\t')" read -r path expect entry; do
    printf '%s\0%s\0%s\0' "$path" "$expect" "$entry"
  done |
  xargs -0 -n 3 -P "$jobs" bash -c 'one "$0" "$1" "$2" "$3" "$4" "$5"' "$peg" "$src" "$here/FSharp.hpeg" >"$out.unsorted"
LC_ALL=C sort -t "$(printf '\t')" -k2,2 "$out.unsorted" >"$out"
rm -f "$out.unsorted"
