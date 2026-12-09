#!/bin/sh
# Makes conformance/fsharp/manifest.tsv (ADR 0114, ADR 0117).
#
# Usage: make-manifest.sh SRC OUT [DETAILS]
#   SRC      the root of dotnet/fsharp at the commit of SOURCE (the archive
#            without its top directory)
#   OUT      the manifest to write
#   DETAILS  optional; the oracle's line for every candidate, with the first
#            error of the rejected ones
#
# The candidates are all .fs, .fsi and .fsx files under tests/, except those
# with #light "off" or #indent "off". Each candidate is parsed with
# FSharpChecker.ParseFile (golden/Oracle). ParseHadErrors false is accept,
# true is reject. Candidates whose parse crashed or timed out are left out,
# and so are the inputs of golden/too-large.txt, which the grammar
# interpreter does not parse in 3 GB of memory (the runner of the
# conformance-languages job of CI stops on them).
# The counts of the excluded candidates are written to the standard error,
# by reason. Needs dotnet (the SDK of net10.0).
set -eu

src=$1
out=$2
details=${3:-}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

(cd "$src" && find tests -type f \( -name '*.fs' -o -name '*.fsi' -o -name '*.fsx' \)) |
  LC_ALL=C sort >"$tmp/all"

: >"$tmp/cand"
: >"$tmp/verbose"
while IFS= read -r p; do
  if grep -qE '#(light|indent)[[:space:]]+"off"' "$src/$p"; then
    printf '%s\n' "$p" >>"$tmp/verbose"
  else
    printf '%s\n' "$p" >>"$tmp/cand"
  fi
done <"$tmp/all"

dotnet build "$here/Oracle/Oracle.fsproj" -c Release -o "$tmp/oracle" >&2
dotnet "$tmp/oracle/Oracle.dll" "$src" <"$tmp/cand" >"$tmp/results"
# The inputs too large for the interpreter get the reason too-large.
awk -F '\t' -v OFS='\t' 'NR == FNR { large[$0] = 1; next } $1 in large { $2 = "too-large" } { print }' \
  "$here/too-large.txt" "$tmp/results" >"$tmp/results.large"
mv "$tmp/results.large" "$tmp/results"

if [ -n "$details" ]; then
  cp "$tmp/results" "$details"
fi

LC_ALL=C awk -F '\t' -v OFS='\t' '
  $2 == "accept" || $2 == "reject" {
    ext = $1; sub(/.*\./, "", ext)
    entry = (ext == "fsi") ? "SignatureFile" : "-"
    print $1, $2, entry, ext
    next
  }
  { excluded[$2]++ }
  END { for (r in excluded) printf "excluded\t%s\t%d\n", r, excluded[r] > "/dev/stderr" }
' "$tmp/results" | LC_ALL=C sort >"$out"

printf 'excluded\tlight-off\t%d\n' "$(wc -l <"$tmp/verbose" | tr -d ' ')" >&2
printf 'candidates\t%d\n' "$(wc -l <"$tmp/cand" | tr -d ' ')" >&2
printf 'manifest\t%d\n' "$(wc -l <"$out" | tr -d ' ')" >&2
