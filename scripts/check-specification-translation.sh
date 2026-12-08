#!/bin/sh
# Checks that the English specification (docs/specifications.md) and its
# Japanese translation (docs/specifications.ja.md) stay together (ADR 0106).
#
#   scripts/check-specification-translation.sh BASE HEAD
#
# It compares the two versions in the tree of HEAD and looks at the change
# from BASE to HEAD:
#
#   1. The two versions have the same multiset of links to ADRs.
#   2. The two versions have the same sequence of heading levels outside the
#      fences.
#   3. The change from BASE to HEAD does not change exactly one of the two
#      versions. An empty BASE, or forty zeros, skips this condition.
#
# It exits with 0 when every condition holds, with 1 when one does not (and
# writes the conditions that do not hold to the standard error), and with 2
# when the arguments are wrong. It runs with the BSD tools of macOS and the
# GNU tools of Linux.
set -u

en=docs/specifications.md
ja=docs/specifications.ja.md
zeros=0000000000000000000000000000000000000000

usage() {
  echo "usage: $0 BASE HEAD" >&2
  exit 2
}

[ $# -eq 2 ] || usage
base=$1
head=$2
[ -n "$head" ] || usage
git rev-parse --quiet --verify "$head^{commit}" >/dev/null || {
  echo "$0: $head is not a commit" >&2
  exit 2
}
check_base=true
if [ -z "$base" ] || [ "$base" = "$zeros" ]; then
  check_base=false
elif ! git rev-parse --quiet --verify "$base^{commit}" >/dev/null; then
  echo "$0: $base is not a commit" >&2
  exit 2
fi

failed=false
fail() {
  echo "$1" >&2
  failed=true
}

# The links to ADRs, one on each line, sorted.
links() {
  git show "$head:$1" | grep -oE '\]\(adr/[0-9]{4}-[^)#]*\.md\)' | sort
}

# The level of each heading outside the fences, one on each line.
headings() {
  git show "$head:$1" | awk '
    /^```/ { fenced = !fenced; next }
    !fenced && /^#/ { match($0, /^#+/); print RLENGTH }
  '
}

present=true
for file in "$en" "$ja"; do
  git cat-file -e "$head:$file" 2>/dev/null || {
    fail "$file is not in $head"
    present=false
  }
done

if $present; then
  [ "$(links "$en")" = "$(links "$ja")" ] ||
    fail "The ADR links of $en and $ja differ (ADR 0106 I1)."
  [ "$(headings "$en")" = "$(headings "$ja")" ] ||
    fail "The headings of $en and $ja differ (ADR 0106 I2)."
fi

if $check_base; then
  changed=$(git diff --no-renames --name-only "$base" "$head") || exit 2
  count=0
  for file in "$en" "$ja"; do
    if printf '%s\n' "$changed" | grep -qxF "$file"; then
      count=$((count + 1))
    fi
  done
  [ "$count" -ne 1 ] ||
    fail "The change from $base to $head changes only one of $en and $ja (ADR 0106 I3)."
fi

if $failed; then
  exit 1
fi
exit 0
