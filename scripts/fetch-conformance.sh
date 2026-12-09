#!/bin/sh
# Fetch the test files of a language of the conformance tests with the
# interpreter (ADR 0114). The files are not committed; this script takes
# them from the GitHub archive of the commit that conformance/LANG/SOURCE
# names, and checks the archive against the SHA-256 of SOURCE first.
#
# Usage: scripts/fetch-conformance.sh [--all] LANG
#
# SOURCE has one KEY=VALUE per line; a line that starts with # is a comment.
#
#   repository=https://github.com/OWNER/REPO
#   tag=the tag of the commit, for the reader
#   commit=the full SHA-1 of the commit
#   sha256=the SHA-256 of https://codeload.github.com/OWNER/REPO/tar.gz/COMMIT
#   license=the license of the files, an SPDX expression
#   license-files=the files of the license, separated by spaces
#
# The archive is kept in ${PEGHS_CONFORMANCE_CACHE:-$HOME/.cache/peg-hs-conformance}
# as OWNER-REPO-COMMIT.tar.gz. When its SHA-256 differs from SOURCE, the
# script removes the archive and exits with 1, and writes nothing under
# conformance/data/. Otherwise it replaces conformance/data/LANG/ with the
# paths of column 1 of conformance/LANG/manifest.tsv and the license files,
# without the top directory of the archive. With --all, it extracts the
# whole archive instead, for the scripts of conformance/LANG/golden/.
#
# PEGHS_CONFORMANCE_ROOT replaces the directory conformance/ (for the
# tests). The tools are curl, tar, and shasum -a 256 or sha256sum.
set -eu

usage() {
  echo "usage: $0 [--all] LANG" >&2
  exit 2
}
all=false
if [ "${1:-}" = --all ]; then
  all=true
  shift
fi
[ $# -eq 1 ] || usage
lang=$1
case "$lang" in
  '' | */* | .*) usage ;;
esac

root=$(cd "$(dirname "$0")/.." && pwd)
conformance=${PEGHS_CONFORMANCE_ROOT:-$root/conformance}
cache=${PEGHS_CONFORMANCE_CACHE:-$HOME/.cache/peg-hs-conformance}
source=$conformance/$lang/SOURCE
manifest=$conformance/$lang/manifest.tsv
if [ ! -f "$source" ]; then
  echo "$0: no $source" >&2
  exit 1
fi

# The value of a key of SOURCE.
value() {
  v=$(sed -n "s/^$1=//p" "$source" | tail -n 1)
  if [ -z "$v" ]; then
    echo "$0: no $1 in $source" >&2
    exit 1
  fi
  printf '%s\n' "$v"
}
repository=$(value repository)
commit=$(value commit)
sha256=$(value sha256)
licenses=$(value license-files)
slug=${repository#https://github.com/}
case "$slug" in
  */*) ;;
  *)
    echo "$0: not a repository of GitHub: $repository" >&2
    exit 1
    ;;
esac

digest() {
  if command -v sha256sum > /dev/null; then
    sha256sum "$1" | awk '{ print $1 }'
  else
    shasum -a 256 "$1" | awk '{ print $1 }'
  fi
}

mkdir -p "$cache"
archive=$cache/$(echo "$slug" | tr / -)-$commit.tar.gz
if [ ! -f "$archive" ]; then
  url=https://codeload.github.com/$slug/tar.gz/$commit
  echo "fetching $url" >&2
  curl -fsSL --retry 3 -o "$archive.part" "$url"
  mv "$archive.part" "$archive"
fi
actual=$(digest "$archive")
if [ "$actual" != "$sha256" ]; then
  echo "$0: the SHA-256 of $archive is $actual, not $sha256 of $source; the archive is removed" >&2
  rm -f "$archive"
  exit 1
fi

if [ "$all" = false ] && [ ! -f "$manifest" ]; then
  echo "$0: no $manifest" >&2
  exit 1
fi

data=$conformance/data
mkdir -p "$data"
work=$(mktemp -d "$data/.fetch-$lang.XXXXXX")
trap 'rm -rf "$work"' EXIT
# The top directory of the archive, the first name of its first entry.
top=$(tar -tzf "$archive" 2> /dev/null | head -n 1 | sed 's|/.*||')
if [ -z "$top" ]; then
  echo "$0: no top directory in $archive" >&2
  exit 1
fi
mkdir "$work/out"
if [ "$all" = true ]; then
  tar -xzf "$archive" -C "$work/out" --strip-components=1
else
  {
    cut -f 1 "$manifest"
    for f in $licenses; do echo "$f"; done
  } | sed '/^$/d' | sort -u | sed "s|^|$top/|" > "$work/list"
  tar -xzf "$archive" -C "$work/out" --strip-components=1 -T "$work/list"
fi
rm -rf "${data:?}/$lang"
mv "$work/out" "$data/$lang"
echo "$data/$lang: $(find "$data/$lang" -type f | wc -l | tr -d ' ') files of $slug at $commit" >&2
