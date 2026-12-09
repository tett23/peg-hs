#!/bin/sh
# Fetch the test files of a language of the conformance tests (ADR 0114,
# ADR 0123). The files are not committed; this script takes them from the
# archive that conformance/LANG/SOURCE names, and checks the archive
# against the SHA-256 of SOURCE first.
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
#   license-files=the files of the license, separated by spaces (optional)
#   include=the paths to extract, separated by spaces (optional)
#
# An archive that is not of GitHub has, in place of repository and commit,
#
#   url=the URL of the archive, a .tar.gz
#
# with sha256 of that archive. A SOURCE with url and any of repository,
# commit or tree fetches nothing and exits with 1.
#
# The archive is kept in ${PEGHS_CONFORMANCE_CACHE:-$HOME/.cache/peg-hs-conformance}
# as OWNER-REPO-COMMIT.tar.gz, or by the last name of url. When its SHA-256
# differs from SOURCE, the script removes the archive and exits with 1, and
# writes nothing under conformance/data/. Otherwise it replaces
# conformance/data/LANG/ with these files, without the top directory of the
# archive, the first that applies:
#
# 1. with --all, the whole archive (for the scripts of conformance/LANG/golden/);
# 2. with conformance/LANG/manifest.tsv, the paths of its column 1 and the
#    license files;
# 3. with include, its paths (a directory with all under it) and the
#    license files;
# 4. otherwise, the whole archive.
#
# A path that is not in the archive fails with 1, and conformance/data/LANG/
# stays as it was.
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
# manifest or of include must be under tree-path.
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
url=$(value url --optional)
licenses=$(value license-files --optional)
include=$(value include --optional)
tree=
if [ -n "$url" ]; then
  for key in repository commit tree; do
    if [ -n "$(value "$key" --optional)" ]; then
      echo "$0: $source has both url and $key" >&2
      exit 1
    fi
  done
  sha256=$(value sha256)
  name=${url##*/}
  case "$name" in
    '' | .*)
      echo "$0: no name of an archive at the end of $url" >&2
      exit 1
      ;;
  esac
  archive=$cache/$name
  what=$url
else
  repository=$(value repository)
  commit=$(value commit)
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
  archive=$cache/$(echo "$slug" | tr / -)-$commit.tar.gz
  url=https://codeload.github.com/$slug/tar.gz/$commit
  what="$slug at $commit"
fi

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
  if [ ! -f "$archive" ]; then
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

data=$conformance/data
mkdir -p "$data"
work=$(mktemp -d "$data/.fetch-$lang.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir "$work/out"
# The paths to extract, one a line, in $work/paths; none for the whole
# archive.
if [ "$all" = false ] && [ -f "$manifest" ]; then
  cut -f 1 "$manifest" > "$work/paths"
elif [ "$all" = false ] && [ -n "$include" ]; then
  for f in $include; do echo "$f"; done > "$work/paths"
else
  all=true
fi
if [ "$all" = false ]; then
  if [ -n "$tree" ] &&
    ! awk -v p="$treepath/" 'substr($0, 1, length(p)) != p { print $0 " is not under " p > "/dev/stderr"; bad = 1 } END { exit bad }' "$work/paths"; then
    exit 1
  fi
  {
    cat "$work/paths"
    for f in $licenses; do echo "$f"; done
  } | sed '/^$/d' | sort -u > "$work/list"
fi
if [ -n "$tree" ]; then
  # A checkout with an index of its own, which leaves the cache as it is.
  # The paths are literal, not patterns.
  if [ "$all" = true ]; then
    echo . > "$work/list"
  fi
  if ! GIT_INDEX_FILE=$work/index git --literal-pathspecs --git-dir="$repo" --work-tree="$work/out" \
    checkout -q "$commit" --pathspec-from-file="$work/list"; then
    echo "$0: a path is not in $commit of $repository" >&2
    exit 1
  fi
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
    if ! tar -xzf "$archive" -C "$work/out" --strip-components=1 -T "$work/list.top"; then
      echo "$0: a path is not in $archive" >&2
      exit 1
    fi
  fi
fi
rm -rf "${data:?}/$lang"
mv "$work/out" "$data/$lang"
echo "$data/$lang: $(find "$data/$lang" -type f | wc -l | tr -d ' ') files of $what" >&2
