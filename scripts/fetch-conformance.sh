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
# A repository whose .gitattributes leaves the tests out of its archives
# (export-ignore, as ocaml/ocaml does with testsuite/tests) is fetched with
# git instead. Its SOURCE has, in place of sha256,
#
#   tree-path=the directory of the tests in the repository
#   tree=the SHA-1 of the tree of tree-path at the commit
#
# The commit alone is fetched into the bare repository OWNER-REPO-COMMIT.git
# of the cache. When the commit is not there, or the tree of tree-path at
# the commit is not tree, the script removes the repository and exits with
# 1, and writes nothing under conformance/data/. Otherwise the files are
# checked out of the commit as from the archive; every path of the
# manifest must be under tree-path.
#
# PEGHS_CONFORMANCE_ROOT replaces the directory conformance/ (for the
# tests). The tools are curl, tar, and shasum -a 256 or sha256sum, and git
# for a SOURCE with tree.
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

# The value of a key of SOURCE, or empty with --optional.
value() {
  v=$(sed -n "s/^$1=//p" "$source" | tail -n 1)
  if [ -z "$v" ] && [ "${2:-}" != --optional ]; then
    echo "$0: no $1 in $source" >&2
    exit 1
  fi
  printf '%s\n' "$v"
}
repository=$(value repository)
commit=$(value commit)
licenses=$(value license-files)
tree=$(value tree --optional)
if [ -n "$tree" ]; then
  treepath=$(value tree-path)
else
  sha256=$(value sha256)
fi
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
if [ -n "$tree" ]; then
  repo=$cache/$(echo "$slug" | tr / -)-$commit.git
  if [ ! -d "$repo" ]; then
    echo "fetching $commit of $repository with git" >&2
    rm -rf "$repo.part"
    git init -q --bare "$repo.part"
    if ! git -C "$repo.part" fetch -q --depth 1 "$repository" "$commit"; then
      rm -rf "$repo.part"
      echo "$0: git could not fetch $commit of $repository" >&2
      exit 1
    fi
    mv "$repo.part" "$repo"
  fi
  actual=$(git -C "$repo" rev-parse -q --verify "$commit^{commit}" || true)
  if [ "$actual" != "$commit" ]; then
    echo "$0: no commit $commit in $repo; the repository is removed" >&2
    rm -rf "$repo"
    exit 1
  fi
  actual=$(git -C "$repo" rev-parse -q --verify "$commit:$treepath" || true)
  if [ "$actual" != "$tree" ]; then
    echo "$0: the tree of $treepath at $commit is ${actual:-missing}, not $tree of $source; the repository is removed" >&2
    rm -rf "$repo"
    exit 1
  fi
else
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
fi

if [ "$all" = false ] && [ ! -f "$manifest" ]; then
  echo "$0: no $manifest" >&2
  exit 1
fi
if [ "$all" = false ] && [ -n "$tree" ] &&
  ! awk -F '\t' -v p="$treepath/" 'substr($1, 1, length(p)) != p { print FILENAME ":" NR ": " $1 " is not under " p > "/dev/stderr"; bad = 1 } END { exit bad }' "$manifest"; then
  exit 1
fi

data=$conformance/data
mkdir -p "$data"
work=$(mktemp -d "$data/.fetch-$lang.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir "$work/out"
if [ "$all" = false ]; then
  {
    cut -f 1 "$manifest"
    for f in $licenses; do echo "$f"; done
  } | sed '/^$/d' | sort -u > "$work/list"
fi
if [ -n "$tree" ]; then
  # A checkout with an index of its own, which leaves the cache as it is.
  # The paths are literal, not patterns.
  if [ "$all" = true ]; then
    echo . > "$work/list"
  fi
  GIT_INDEX_FILE=$work/index git --literal-pathspecs --git-dir="$repo" --work-tree="$work/out" \
    checkout -q "$commit" --pathspec-from-file="$work/list"
else
  # The top directory of the archive, the first name of its first entry.
  top=$(tar -tzf "$archive" 2> /dev/null | head -n 1 | sed 's|/.*||')
  if [ -z "$top" ]; then
    echo "$0: no top directory in $archive" >&2
    exit 1
  fi
  if [ "$all" = true ]; then
    tar -xzf "$archive" -C "$work/out" --strip-components=1
  else
    sed "s|^|$top/|" "$work/list" > "$work/list.top"
    tar -xzf "$archive" -C "$work/out" --strip-components=1 -T "$work/list.top"
  fi
fi
rm -rf "${data:?}/$lang"
mv "$work/out" "$data/$lang"
echo "$data/$lang: $(find "$data/$lang" -type f | wc -l | tr -d ' ') files of $slug at $commit" >&2
