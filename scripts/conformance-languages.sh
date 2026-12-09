#!/bin/sh
# The conformance test of a language with the interpreter (ADR 0114): the
# grammar conformance/LANG/<Grammar>.hpeg, run by libpeghs on the inputs of
# conformance/LANG/cases/ and of conformance/LANG/manifest.tsv.
#
# Usage: scripts/conformance-languages.sh LANG LIBPEGHS PEG_HS [--snapshot | --cases]
#
# LIBPEGHS is the directory of scripts/build-peghs.sh, whose shared library
# packages/peg-clib/test/codes.c links. PEG_HS is the peg-hs executable.
# The grammar is Rust.hpeg, Scala3.hpeg, FSharp.hpeg, Koka.hpeg,
# Idris2.hpeg, OCaml.hpeg or Lua.hpeg for rust, scala3, fsharp, koka,
# idris2, ocaml or lua, and the only *.hpeg of conformance/LANG/ for another
# LANG. Without the grammar, the script says so and exits with 0.
#
# 1. The cases. A file of cases/ is named
#    adr<NNNN>_i<n>_<content>[.<entry>].<accept|reject>.<ext>: codes.c must
#    give 0 for accept and 1 for reject, with the rule <entry> of %entry, or
#    the start rule without it. A file with the same name and the extension
#    cst.json instead of <ext> holds the CST shape of the input: the cst of
#    `peg-hs parse --interpret --format json`, where each node of the type
#    rule or error is {"type": TYPE, "kind": KIND, "children": [...]}, and
#    the nodes of the type token (the text, the white space and the
#    comments, which are the tokens of %trivia) are left out; ranges and
#    labels are left out. The file is compared after jq -S, so its layout
#    and the order of its keys do not matter. Any difference fails.
# 2. The manifest (not with --cases). Each line of manifest.tsv is
#    PATH<TAB>accept|reject<TAB>ENTRY<TAB>GROUP, PATH relative to
#    conformance/data/LANG/ (scripts/fetch-conformance.sh). codes.c parses
#    every input; for each group and in total, the script writes the
#    numbers of the inputs: accept, accept with 0, reject, reject with 1,
#    mismatched (accept with 1, reject with 0), with 2 (not UTF-8), and
#    with another code. A mismatch does not fail; another code fails. The
#    first 20 inputs that do not give 2 are parsed again with
#    `peg-hs parse --interpret --format json`, whose exit status must be the
#    code of codes.c (ADR 0114 I2).
# 3. The mismatched accept inputs are parsed again with
#    `peg-hs parse --interpret --format json`, and counted by the expected
#    symbols of their first syntax error, the texts of its expected joined
#    with spaces. The ten largest counts are written with an example input;
#    with --snapshot, all of them.
#
# The output is Markdown, for the snapshots of docs/conformance/LANG/ and
# the summary of CI. The script exits with 1 when the grammar does not load
# or loads with warnings, a case fails, an input gives another code, or the
# check of I2 fails. PEGHS_CONFORMANCE_ROOT replaces the directory
# conformance/ (for the tests). The tools are cc, jq and awk.
set -eu

usage() {
  echo "usage: $0 LANG LIBPEGHS PEG_HS [--snapshot | --cases]" >&2
  exit 2
}
[ $# -eq 3 ] || [ $# -eq 4 ] || usage
lang=$1
mode=${4:-}
case "$mode" in
  '' | --snapshot | --cases) ;;
  *) usage ;;
esac
case "$lang" in
  '' | */* | .*) usage ;;
esac
lib=$(cd "$2" && pwd)
peghs=$3
case "$peghs" in
  /*) ;;
  */*) peghs=$(pwd)/$peghs ;;
esac
root=$(cd "$(dirname "$0")/.." && pwd)
conformance=$(cd "${PEGHS_CONFORMANCE_ROOT:-$root/conformance}" && pwd)
dir=$conformance/$lang

case "$lang" in
  rust) grammar=Rust.hpeg ;;
  scala3) grammar=Scala3.hpeg ;;
  fsharp) grammar=FSharp.hpeg ;;
  koka) grammar=Koka.hpeg ;;
  idris2) grammar=Idris2.hpeg ;;
  ocaml) grammar=OCaml.hpeg ;;
  lua) grammar=Lua.hpeg ;;
  *)
    grammar=$(cd "$dir" 2> /dev/null && ls -- *.hpeg 2> /dev/null || true)
    if [ "$(printf '%s\n' "$grammar" | sed '/^$/d' | wc -l)" -gt 1 ]; then
      echo "$0: more than one grammar in $dir" >&2
      exit 1
    fi
    ;;
esac
if [ -z "$grammar" ] || [ ! -f "$dir/$grammar" ]; then
  echo "No grammar of $lang in $dir; skipped."
  exit 0
fi
grammar=$dir/$grammar

work=$(mktemp -d "${TMPDIR:-/tmp}/conformance-languages.XXXXXX")
trap 'rm -rf "$work"' EXIT
${CC:-cc} -O1 -Wall -Wextra -Werror -I"$lib/include" "$root/packages/peg-clib/test/codes.c" \
  -L"$lib/lib/shared" -lpeghs -Wl,-rpath,"$lib/lib/shared" -o "$work/peghs-codes"
codes() {
  if ! "$work/peghs-codes" "$grammar"; then
    echo "$0: codes.c failed on $grammar" >&2
    exit 1
  fi
}
# Parse with the CLI: ENTRY PATH, the JSON to standard output.
parse() {
  if [ "$1" = - ]; then
    "$peghs" parse --interpret --format json "$grammar" "$2" 2> /dev/null < /dev/null
  else
    "$peghs" parse --interpret --format json --entry "$1" "$grammar" "$2" 2> /dev/null < /dev/null
  fi
}
# shellcheck disable=SC2016
shape='def shape: select(.type != "token") | {type, kind, children: [(.children // [])[] | shape]}; .cst | shape'
status=0

echo "## $lang"
echo
echo "Grammar: \`${grammar#"$conformance"/}\`."
echo

# 1. The cases.
if [ -d "$dir/cases" ]; then
  : > "$work/cases"
  for f in "$dir"/cases/*; do
    [ -f "$f" ] || continue
    name=$(basename "$f")
    case "$name" in
      *.cst.json) continue ;;
    esac
    stem=${name%.*}
    want=${stem##*.}
    rest=${stem%.*}
    case "$want" in
      accept) code=0 ;;
      reject) code=1 ;;
      *)
        echo "- \`$name\`: the name has no .accept or .reject"
        status=1
        continue
        ;;
    esac
    case "$rest" in
      *.*) entry=${rest##*.} ;;
      *) entry=- ;;
    esac
    printf '%s\t%s\t%s\t%s\n' "$entry" "$f" "$code" "$stem" >> "$work/cases"
  done
  cut -f 1,2 "$work/cases" | codes > "$work/cases.codes"
  n=$(wc -l < "$work/cases" | tr -d ' ')
  failed=$(paste "$work/cases" "$work/cases.codes" | awk -F '\t' '$3 != $5 { n++; print "- `" $4 "`: " $5 " instead of " $3 > "/dev/stderr" } END { print n + 0 }' 2> "$work/cases.failed")
  for json in "$dir"/cases/*.cst.json; do
    [ -f "$json" ] || continue
    stem=$(basename "$json" .cst.json)
    input=$(awk -F '\t' -v s="$stem" '$4 == s { print $1 "\t" $2 }' "$work/cases")
    if [ -z "$input" ]; then
      echo "- \`$stem.cst.json\`: no input of that name" >> "$work/cases.failed"
      failed=$((failed + 1))
      continue
    fi
    parse "$(printf '%s' "$input" | cut -f 1)" "$(printf '%s' "$input" | cut -f 2)" > "$work/parsed.json" || true
    if ! jq -cS "$shape" "$work/parsed.json" > "$work/got.json" 2> /dev/null ||
      ! jq -cS . "$json" > "$work/want.json" ||
      ! cmp -s "$work/got.json" "$work/want.json"; then
      echo "- \`$stem\`: the CST shape differs from \`$stem.cst.json\`; it is $(cat "$work/got.json")" >> "$work/cases.failed"
      failed=$((failed + 1))
    fi
  done
  echo "Cases: $n inputs, $failed failed."
  echo
  if [ "$failed" -ne 0 ]; then
    cat "$work/cases.failed"
    echo
    status=1
  fi
fi
if [ "$mode" = --cases ]; then
  exit "$status"
fi

# 2. The manifest.
manifest=$dir/manifest.tsv
data=$conformance/data/$lang
if [ ! -f "$manifest" ]; then
  echo "$0: no $manifest" >&2
  exit 1
fi
if ! awk -F '\t' 'NF != 4 || ($2 != "accept" && $2 != "reject") || $1 == "" || $3 == "" || $4 == "" { print FILENAME ":" NR ": not PATH<TAB>accept|reject<TAB>ENTRY<TAB>GROUP" > "/dev/stderr"; bad = 1 } END { exit bad }' "$manifest"; then
  exit 1
fi
if [ -s "$manifest" ] && [ ! -d "$data" ]; then
  echo "$0: no $data; run scripts/fetch-conformance.sh $lang" >&2
  exit 1
fi
mkdir -p "$data"
awk -F '\t' '{ print $3 "\t" $1 }' "$manifest" > "$work/lines"
(cd "$data" && codes < "$work/lines") > "$work/codes"
# PATH EXPECT ENTRY GROUP CODE
paste "$manifest" "$work/codes" | cut -f 1-5 > "$work/results"

echo "| Group | accept | accept with 0 | reject | reject with 1 | mismatched | with 2 | with others |"
echo "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
awk -F '\t' '
  function add(g) {
    groups[g] = 1
    if ($2 == "accept") accept[g]++; else reject[g]++
    if ($5 == "2") two[g]++
    else if ($5 != "0" && $5 != "1") others[g]++
    else if ($2 == "accept" && $5 == "0") ok0[g]++
    else if ($2 == "reject" && $5 == "1") ok1[g]++
    else mismatched[g]++
  }
  function row(g, name) {
    printf "| %s | %d | %d | %d | %d | %d | %d | %d |\n", name, accept[g], ok0[g], reject[g], ok1[g], mismatched[g], two[g], others[g]
  }
  { add("g:" $4); add("total") }
  END {
    n = 0
    for (g in groups) if (g != "total") names[++n] = g
    for (i = 2; i <= n; i++) for (j = i; j > 1 && names[j - 1] > names[j]; j--) { t = names[j]; names[j] = names[j - 1]; names[j - 1] = t }
    for (i = 1; i <= n; i++) row(names[i], substr(names[i], 3))
    row("total", "Total")
  }' "$work/results"
echo

others=$(awk -F '\t' '$5 != "0" && $5 != "1" && $5 != "2"' "$work/results")
if [ -n "$others" ]; then
  echo "Inputs with another code:"
  echo
  printf '%s\n' "$others" | awk -F '\t' '{ print "- `" $1 "`: " $5 }'
  echo
  status=1
fi

# I2: the code of codes.c is the exit status of the CLI.
awk -F '\t' '$5 != "2"' "$work/results" | head -n 20 > "$work/first"
while IFS='	' read -r path _ entry _ code; do
  cli=0
  (cd "$data" && parse "$entry" "$path" > /dev/null) || cli=$?
  if [ "$cli" != "$code" ]; then
    echo "- \`$path\`: codes.c gives $code, and \`peg-hs parse --interpret\` exits with $cli"
    status=1
  fi
done < "$work/first"

# 3. The expected symbols of the mismatched accept inputs.
awk -F '\t' '$2 == "accept" && $5 == "1" { print $3 "\t" $1 }' "$work/results" > "$work/mismatched"
if [ -s "$work/mismatched" ]; then
  : > "$work/expected"
  while IFS='	' read -r entry path; do
    expected=$( (cd "$data" && parse "$entry" "$path") | jq -r '[(.errors[0].expected // [])[] | .text] | join(" ")' 2> /dev/null || true)
    printf '%s\t%s\n' "${expected:-(none)}" "$path" >> "$work/expected"
  done < "$work/mismatched"
  if [ "$mode" = --snapshot ]; then
    limit=0
    echo "The expected symbols of the first syntax error of the mismatched accept inputs:"
  else
    limit=10
    echo "The expected symbols of the first syntax error of the mismatched accept inputs (the ten largest counts):"
  fi
  echo
  echo "| Inputs | Expected | Example |"
  echo "| ---: | --- | --- |"
  awk -F '\t' '{ n[$1]++; if (!($1 in ex)) ex[$1] = $2 } END { for (k in n) print n[k] "\t" k "\t" ex[k] }' "$work/expected" |
    sort -t "$(printf '\t')" -k 1,1nr -k 2,2 |
    awk -F '\t' -v limit="$limit" 'limit == 0 || NR <= limit { gsub(/\|/, "\\|", $2); gsub(/`/, "\\`", $2); print "| " $1 " | " $2 " | `" $3 "` |" }'
  echo
fi

exit "$status"
