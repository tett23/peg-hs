#!/bin/sh
# The grammars of the conformance tests with libpeghs (ADR 0113, A4): each
# grammar is loaded with peghs_grammar_load, and each valid input of its
# conformance test is parsed with peghs_parse, which must give 0 or 1. Every
# input of Lua must give 0, and its grammar must load without warnings: it
# has only the predicates that the interpreter evaluates (ADR 0114). The
# numbers of the inputs that give 0 are printed, for the snapshots of
# docs/conformance/.
#
# Usage: scripts/conformance-peghs.sh LIBPEGHS COMMONMARK
#
# LIBPEGHS is the directory of scripts/build-peghs.sh, whose shared library
# the program links. COMMONMARK is the directory that the CommonMark
# conformance test writes with --write-inputs: the examples of the spec
# (block/), and the texts of their leaf blocks (inline/). The inputs are
#
# - TOML: the valid files of toml-test 1.1.0 (files-toml-1.1.0)
# - Lua (with GNU sed): the files of the tests of Lua 5.5.1, read as Latin-1 as the test
#   does, encoded in UTF-8, without a first line that starts with #
# - CommonMark: the 652 examples (Block.hpeg) and the texts of their leaf
#   blocks (Inline.hpeg)
set -eu

if [ $# -ne 2 ]; then
  echo "usage: $0 LIBPEGHS COMMONMARK" >&2
  exit 2
fi
lib=$(cd "$1" && pwd)
commonmark=$(cd "$2" && pwd)
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

${CC:-cc} -O1 -Wall -Wextra -Werror -I"$lib/include" "$root/packages/peg-clib/test/count.c" \
  -L"$lib/lib/shared" -lpeghs -Wl,-rpath,"$lib/lib/shared" -o "$work/peghs-count"
${CC:-cc} -O1 -Wall -Wextra -Werror -I"$lib/include" "$root/packages/peg-clib/test/codes.c" \
  -L"$lib/lib/shared" -lpeghs -Wl,-rpath,"$lib/lib/shared" -o "$work/peghs-codes"

cd "$root/conformance"
status=0

toml=data/toml-test
grep '^valid/.*\.toml$' "$toml/files-toml-1.1.0" | sed "s|^|$toml/|" > "$work/toml.txt"
# shellcheck disable=SC2046
"$work/peghs-count" toml/Toml.hpeg $(cat "$work/toml.txt") || status=1

mkdir -p "$work/lua"
for f in data/lua-5.5.1-tests/*.lua; do
  # GNU sed keeps a last line without a newline as it is.
  iconv -f ISO-8859-1 -t UTF-8 "$f" | sed '1s/^#.*$//' > "$work/lua/$(basename "$f")"
done
"$work/peghs-count" lua/Lua.hpeg "$work"/lua/*.lua || status=1
for f in "$work"/lua/*.lua; do printf '%s\t%s\n' - "$f"; done > "$work/lua.txt"
# codes.c exits with 1 on the warnings of the grammar.
"$work/peghs-codes" lua/Lua.hpeg < "$work/lua.txt" > "$work/lua.codes" || status=1
if awk -F '\t' '$1 != "0" { print "lua/Lua.hpeg: " $2 " gives " $1; bad = 1 } END { exit !bad }' "$work/lua.codes"; then
  status=1
fi

"$work/peghs-count" commonmark/Block.hpeg "$commonmark"/block/*.md || status=1
"$work/peghs-count" commonmark/Inline.hpeg "$commonmark"/inline/*.md || status=1

exit "$status"
