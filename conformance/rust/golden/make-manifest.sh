#!/bin/sh
# Make conformance/rust/manifest.tsv from the tests of rust-lang/rust (ADR 0114, ADR 0115).
#
# usage: make-manifest.sh SRC [OUT]
#   SRC  the root of rust-lang/rust at the tag of SOURCE (it needs tests/ui)
#   OUT  the manifest to write (default: manifest.tsv in the parent of this directory)
#
# Each candidate is parsed with
#   RUSTC_BOOTSTRAP=1 rustc +$RUST_TOOLCHAIN --edition E -Zunpretty=normal FILE
# (killed by SIGALRM from perl after TIMEOUT seconds; status 142 is a timeout).
# Exit status 0 is accept and 1 is reject. Other statuses, timeouts and the edition
# "future" are excluded; the counts of the excluded candidates are written by reason on
# the standard error.
#
# Environment: RUST_TOOLCHAIN (default 1.100.1), JOBS (default 2), TIMEOUT in seconds
# (default 60).
set -eu

src=${1:?usage: make-manifest.sh SRC [OUT]}
here=$(cd "$(dirname "$0")" && pwd)
out=${2:-$here/../manifest.tsv}
case $out in /*) ;; *) out=$(pwd)/$out ;; esac
toolchain=${RUST_TOOLCHAIN:-1.100.1}
jobs=${JOBS:-2}
limit=${TIMEOUT:-60}
export toolchain limit

work=$(mktemp -d "${TMPDIR:-/tmp}/rust-manifest.XXXXXX")
trap 'rm -rf "$work"' EXIT

cd "$src"
export LC_ALL=C

# Candidates: tests/ui/**.rs with a check-pass, run-pass or build-pass header (without a
# revision), and every tests/ui/parser/**.rs.
{
  grep -rlE --include='*.rs' '^//@ ?(check|run|build)-pass([[:space:]]|$)' tests/ui
  find tests/ui/parser -type f -name '*.rs'
} | sort -u > "$work/candidates"

# One candidate: writes "path<TAB>status<TAB>edition". The edition is that of the first
# "//@ edition:" header (without a revision), the first edition of a range, and 2015
# without the header.
tr '\n' '\0' < "$work/candidates" |
  xargs -0 -n 1 -P "$jobs" sh -c '
    f=$1
    e=$(grep -m1 -E "^//@ ?edition: ?" "$f" | sed -E "s|^//@ ?edition: ?||; s|[[:space:]].*\$||; s|[.][.].*\$||" || true)
    e=${e:-2015}
    if [ "$e" = future ]; then
      printf "%s\tfuture\t%s\n" "$f" "$e"
      exit 0
    fi
    s=0
    RUSTC_BOOTSTRAP=1 perl -e "alarm shift; exec @ARGV" "$limit" rustc "+$toolchain" --edition "$e" -Zunpretty=normal "$f" >/dev/null 2>&1 || s=$?
    printf "%s\t%s\t%s\n" "$f" "$s" "$e"
  ' sh > "$work/results"

sort "$work/results" > "$work/sorted"
awk -F '\t' '
  $2 == "0" { print $1 "\taccept\t-\t" $3; next }
  $2 == "1" { print $1 "\treject\t-\t" $3; next }
' "$work/sorted" > "$out"

{
  printf 'candidates\t%s\n' "$(wc -l < "$work/candidates" | tr -d ' ')"
  printf 'accept\t%s\n' "$(awk -F '\t' '$2 == "accept"' "$out" | wc -l | tr -d ' ')"
  printf 'reject\t%s\n' "$(awk -F '\t' '$2 == "reject"' "$out" | wc -l | tr -d ' ')"
  awk -F '\t' '
    $2 == "future" { n["edition future"]++; next }
    $2 == "142" { n["timeout"]++; next }
    $2 != "0" && $2 != "1" { n["exit status " $2]++ }
    END { for (k in n) print "excluded: " k "\t" n[k] }
  ' "$work/sorted" | sort
} >&2
