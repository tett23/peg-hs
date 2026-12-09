#!/bin/sh
# Writes conformance/ocaml/manifest.tsv from the OCaml 5.5.2 test suite
# (root ADR 0114, root ADR 0120).
#
# usage: make-manifest.sh SRC > manifest.tsv
#
# SRC is the root of the ocaml/ocaml tree at the tag 5.5.2. The candidates are
# the .ml and .mli files under testsuite/tests that do not contain [%%expect.
# Each candidate is parsed with `ocamlc -stop-after parsing -c`:
#   exit status 0                                        -> accept
#   output with "Syntax error", "Illegal character"
#   or "not terminated" (case-sensitive)                 -> reject
#   anything else (timeout, signal, other errors)        -> excluded
# The counts of the excluded candidates by reason go to the standard error,
# followed by the excluded candidates under testsuite/tests/parse-errors and
# testsuite/tests/lexing, and then all excluded candidates, each with its
# reason and the first error line of its output.
#
# Set OCAMLC to use another ocamlc than the one on PATH.
set -eu

if [ $# -ne 1 ]; then
  echo "usage: make-manifest.sh SRC > manifest.tsv" >&2
  exit 2
fi
src=$(cd "$1" && pwd)
ocamlc=${OCAMLC:-ocamlc}
if ! command -v timeout >/dev/null; then
  echo "error: timeout (GNU coreutils) is not on PATH" >&2
  exit 1
fi
version=$("$ocamlc" -version)
if [ "$version" != 5.5.2 ]; then
  echo "error: ocamlc is $version, but the manifest needs 5.5.2" >&2
  exit 1
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/make-manifest.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/run"

(cd "$src" && find testsuite/tests -type f \( -name '*.ml' -o -name '*.mli' \)) |
  LC_ALL=C sort >"$tmp/all"

expect=0
timeout=0
signal=0
other=0
: >"$tmp/manifest"
: >"$tmp/excluded"
while IFS= read -r path; do
  if grep -qF '[%%expect' "$src/$path"; then
    expect=$((expect + 1))
    continue
  fi
  case $path in
    *.mli) entry=Interface group=mli ;;
    *) entry=- group=ml ;;
  esac
  # Parse in an empty directory, so that nothing is written into the tree.
  set +e
  (cd "$tmp/run" && timeout 60 "$ocamlc" -stop-after parsing -c "$src/$path") \
    >"$tmp/out" 2>&1
  status=$?
  set -e
  reason=
  if [ "$status" -eq 0 ]; then
    printf '%s\taccept\t%s\t%s\n' "$path" "$entry" "$group" >>"$tmp/manifest"
  elif [ "$status" -eq 124 ]; then
    reason=timeout
    timeout=$((timeout + 1))
  elif [ "$status" -gt 128 ]; then
    reason=signal
    signal=$((signal + 1))
  elif grep -q -e 'Syntax error' -e 'Illegal character' -e 'not terminated' "$tmp/out"; then
    printf '%s\treject\t%s\t%s\n' "$path" "$entry" "$group" >>"$tmp/manifest"
  else
    reason=other
    other=$((other + 1))
  fi
  if [ -n "$reason" ]; then
    first=$(grep -m 1 -e 'Error' "$tmp/out" || head -n 1 "$tmp/out")
    printf '%s\t%s\t%s\n' "$path" "$reason" "$first" >>"$tmp/excluded"
  fi
done <"$tmp/all"

cat "$tmp/manifest"

{
  echo "files (.ml, .mli): $(wc -l <"$tmp/all" | tr -d ' ')"
  echo "not candidates ([%%expect): $expect"
  echo "accept: $(grep -c "$(printf '\taccept\t')" "$tmp/manifest" || true)"
  echo "reject: $(grep -c "$(printf '\treject\t')" "$tmp/manifest" || true)"
  echo "excluded (timeout): $timeout"
  echo "excluded (signal): $signal"
  echo "excluded (other errors): $other"
  if grep -q -e '^testsuite/tests/parse-errors/' -e '^testsuite/tests/lexing/' "$tmp/excluded"; then
    echo "excluded under parse-errors and lexing (check the messages):"
    grep -e '^testsuite/tests/parse-errors/' -e '^testsuite/tests/lexing/' "$tmp/excluded"
  fi
  if [ -s "$tmp/excluded" ]; then
    echo "all excluded candidates:"
    cat "$tmp/excluded"
  fi
} >&2
