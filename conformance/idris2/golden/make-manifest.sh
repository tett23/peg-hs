#!/bin/sh
# Makes conformance/idris2/manifest.tsv with the reference compiler (ADR 0119).
#
# usage: make-manifest.sh SRC [OUT]
#
# SRC is the extracted archive of idris-lang/Idris2 at the commit of SOURCE
# (the directory that holds tests/). OUT defaults to manifest.tsv in the
# parent directory of this script. idris2 v0.8.0 must be on PATH (or set
# IDRIS2), with the libraries of `make install` (prelude, base, contrib,
# network, test, linear).
#
# Each candidate (every tests/**/*.idr) is checked in its test directory (the
# nearest directory above it with a `run` file) with
#   idris2 --no-banner --console-width 0 --no-color --timing 2
#          -p contrib -p network -p test -p linear --check FILE
# after removing build/, so that the file is always parsed again.
# Classification:
#   - the timing line "Parsing FILE" followed by "Reading imports": the whole
#     file was parsed (ProcessIdr.processMod reads the imports only after
#     runParser returned Right) -> accept;
#   - "Parsing FILE" followed by "Module name ... does not match file name":
#     processMod checks the module name after runParser returned Right and
#     before it reads the imports, so the whole file was parsed -> accept;
#   - "Parsing FILE" without "Reading imports" after it -> reject;
#   - FILE was never parsed (an import was not found, a module that it imports
#     failed, or its header failed): reject when the output has
#     "Couldn't parse" or "Parse error" (the texts of ADR 0119), otherwise
#     excluded as not-reached;
#   - the check timed out before the file was parsed -> excluded as timeout.
# The counts of excluded candidates are written to the standard error, with
# the candidates of tests/idris2/error/perror* that were classified accept.
set -eu

IDRIS2=${IDRIS2:-idris2}
TIMEOUT=${IDRIS2_TIMEOUT:-300}
JOBS=${JOBS:-4}

if [ "${1:-}" = "--job" ]; then
  # Internal: check the candidates of one test directory, one after another.
  root=$2
  job=$3
  tdir=$(head -n 1 "$job")
  tail -n +2 "$job" | while IFS= read -r f; do
    rel=${f#"$tdir"/}
    log="$root/logs/$(printf '%s' "$f" | tr '/ ' '__').log"
    st=0
    (cd "$root/$tdir" && rm -rf build &&
      timeout "$TIMEOUT" "$IDRIS2" --no-banner --console-width 0 --no-color \
        --timing 2 -p contrib -p network -p test -p linear --check "$rel" \
        >"$log" 2>&1) || st=$?
    printf 'EXIT %s\n' "$st" >>"$log"
    printf '%s\t%s\n' "$f" "$rel" >"$log.name"
  done
  rm -rf "${root:?}/$tdir/build"
  exit 0
fi

if [ $# -lt 1 ]; then
  echo "usage: make-manifest.sh SRC [OUT]" >&2
  exit 2
fi
src=$(cd "$1" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
out=${2:-"$here/../manifest.tsv"}
case $out in /*) ;; *) out="$(pwd)/$out" ;; esac
work=${WORK:-$(mktemp -d)}
mkdir -p "$work/logs" "$work/jobs"
rm -rf "${work:?}/tests"
cp -R "$src/tests" "$work/tests"

cd "$work"
# The test directory of each candidate, then one job per test directory.
find tests -name '*.idr' -type f | LC_ALL=C sort | while IFS= read -r f; do
  d=$(dirname "$f")
  while [ "$d" != tests ] && [ ! -f "$d/run" ]; do d=$(dirname "$d"); done
  printf '%s\t%s\n' "$d" "$f"
done | LC_ALL=C sort >candidates.tsv
awk -F '\t' -v jobs="$work/jobs" '
  $1 != prev { n++; prev = $1; file = sprintf("%s/%05d", jobs, n); print $1 > file }
  { print $2 >> file; close(file) }
' candidates.tsv
ls jobs | sed "s|^|$work/jobs/|" |
  xargs -P "$JOBS" -n 1 sh "$here/make-manifest.sh" --job "$work"

# Classify each log.
: >results.tsv
for name in logs/*.log.name; do
  log=${name%.name}
  IFS="$(printf '\t')" read -r f rel <"$name"
  r=$(awk -v rel="$rel" '
    /^TIMING \+\+ Parsing / {
      s = $0; sub(/^TIMING \+\+ Parsing /, "", s); sub(/: [0-9.]+s$/, "", s)
      if (s == rel || s == "./" rel || substr(s, length(s) - length(rel)) == "/" rel) { seen = 1; reading = 0 }
      next
    }
    seen && /^TIMING \+\+ Reading imports/ { reading = 1 }
    seen && /^Error: Module name .* does not match file name/ { reading = 1 }
    /Couldn.t parse|Parse error/ { perr = 1 }
    /^EXIT / { st = $2 }
    END {
      if (seen && reading) print "accept"
      else if (seen && st != 124) print "reject"
      else if (perr) print "reject"
      else if (st == 124) print "timeout"
      else print "not-reached"
    }' "$log")
  group=$(printf '%s' "$f" | awk -F/ '{ print (NF > 2) ? $2 : "root" }')
  printf '%s\t%s\t-\t%s\n' "$f" "$r" "$group" >>results.tsv
done

LC_ALL=C sort results.tsv | awk -F '\t' '$2 == "accept" || $2 == "reject"' >"$out"
echo "candidates: $(wc -l <results.tsv | tr -d ' ')" >&2
awk -F '\t' '{ n[$2]++ } END { for (k in n) printf "%s: %d\n", k, n[k] }' results.tsv |
  LC_ALL=C sort >&2
echo "excluded by reason:" >&2
awk -F '\t' '$2 != "accept" && $2 != "reject" { n[$2]++ } END { for (k in n) printf "  %s: %d\n", k, n[k] }' results.tsv |
  LC_ALL=C sort >&2
echo "perror candidates classified accept (check their outputs):" >&2
awk -F '\t' '$1 ~ /^tests\/idris2\/error\/perror/ && $2 == "accept" { print "  " $1 }' results.tsv |
  LC_ALL=C sort >&2
