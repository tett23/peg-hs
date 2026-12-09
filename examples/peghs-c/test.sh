#!/bin/sh
# Builds the example of libpeghs from C (ADR 0113) with the static and with
# the dynamic library, and runs it (A1). The dynamic library is copied to
# another directory first, and the example runs with LD_LIBRARY_PATH and
# DYLD_LIBRARY_PATH empty (A2); the copies must look for their dependencies
# only in their own directory.
#
#   examples/peghs-c/test.sh LIBPEGHS
#
# LIBPEGHS is the directory of scripts/build-peghs.sh. CC names the C
# compiler (default: cc).
set -eu

if [ $# -ne 1 ]; then
  echo "usage: $0 LIBPEGHS" >&2
  exit 2
fi
lib=$(cd "$1" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
cc=${CC:-cc}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

failures=0
pass() { echo "ok: $1"; }
fail() {
  echo "FAIL: $1"
  failures=$((failures + 1))
}

# The C libraries that the static library needs (README.md).
case "$(uname -s)" in
  Darwin) static="$lib/lib/libpeghs.a -liconv -lffi" ;;
  *) static="-no-pie $lib/lib/libpeghs.a -lgmp -lffi -lm -lrt -ldl -lpthread" ;;
esac

# The dynamic library, in a directory of its own.
cp -R "$lib/lib/shared" "$work/moved"

# shellcheck disable=SC2086
"$cc" -O1 -I"$lib/include" "$here/main.c" $static -o "$work/sum-static"
"$cc" -O1 -I"$lib/include" "$here/main.c" -L"$work/moved" -lpeghs -Wl,-rpath,"$work/moved" -o "$work/sum-shared"

printf '1+22+333' > "$work/ok.txt"
printf '1+' > "$work/bad.txt"
for kind in static shared; do
  set +e
  out=$(LD_LIBRARY_PATH='' DYLD_LIBRARY_PATH='' "$work/sum-$kind" "$here/Sum.hpeg" "$work/ok.txt" 2> /dev/null)
  ok=$?
  LD_LIBRARY_PATH='' DYLD_LIBRARY_PATH='' "$work/sum-$kind" "$here/Sum.hpeg" "$work/bad.txt" > /dev/null 2>&1
  bad=$?
  set -e
  case "$out" in
    '{"cst":{"type":"rule","kind":"Sum",'*'"end":{"offset":8,'*) ;;
    *) out="" ;;
  esac
  if [ "$ok" = 0 ] && [ -n "$out" ] && [ "$bad" = 1 ]; then
    pass "A1: the example with the $kind library"
  else
    fail "A1: the example with the $kind library (exit $ok and $bad): $out"
  fi
done

# A2: what the copies of the dynamic library depend on.
case "$(uname -s)" in
  Darwin)
    for f in "$work"/moved/*.dylib; do
      deps=$(otool -L "$f" | tail -n +2 | awk '{ print $1 }' | grep -v -e '^@rpath/' -e '^@loader_path/' -e '^/usr/lib/' -e '^/System/' || true)
      rpaths=$(otool -l "$f" | awk '$1 == "cmd" { cmd = $2 } cmd == "LC_RPATH" && $1 == "path" { print $2 }')
      [ -z "$deps" ] || fail "A2: $(basename "$f") depends on $deps"
      [ "$rpaths" = @loader_path ] || fail "A2: the LC_RPATH of $(basename "$f") is $rpaths"
    done
    ;;
  *)
    for f in "$work"/moved/*.so; do
      missing=$(LD_LIBRARY_PATH='' ldd "$f" | grep 'not found' || true)
      runpath=$(readelf -d "$f" | sed -n 's/.*(RUNPATH).*\[\(.*\)\]/\1/p')
      [ -z "$missing" ] || fail "A2: $(basename "$f"): $missing"
      [ "$runpath" = '$ORIGIN' ] || fail "A2: the RUNPATH of $(basename "$f") is $runpath"
    done
    ;;
esac
[ "$failures" = 0 ] && pass "A2: the copies of lib/shared find their dependencies in their directory"

if [ "$failures" != 0 ]; then
  echo "$failures failed"
  exit 1
fi
