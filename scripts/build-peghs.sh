#!/bin/sh
# Build libpeghs, the grammar interpreter as a C library (ADR 0113), into
# the directory given:
#
#   OUT/include/peghs.h
#   OUT/lib/libpeghs.a        -staticlib -threaded: the RTS and every package
#   OUT/lib/shared/           -shared -dynamic -threaded: libpeghs.so (or
#                             .dylib) and the libHS* libraries it needs, each
#                             looking for the others in its own directory
#   OUT/LICENSE, OUT/README.md, OUT/licenses/
#
# Usage: scripts/build-peghs.sh OUT
# CABAL names the cabal to use (default: cabal). The packages are those of
# the build-depends of peg-clib, and nothing else (-hide-all-packages).
set -eu

if [ $# -ne 1 ]; then
  echo "usage: $0 OUT" >&2
  exit 2
fi
mkdir -p "$1"
out=$(cd "$1" && pwd)
root=$(cd "$(dirname "$0")/.." && pwd)
cabal=${CABAL:-cabal}
cd "$root"

"$cabal" build peg-clib >&2
pkg=packages/peg-clib
# Paths_peg_clib, which cabal generates, has the version.
autogen=$(find dist-newstyle/build -type d -path '*/peg-clib-*/build/autogen' | head -n 1)
if [ -z "$autogen" ]; then
  echo "$0: no autogen directory of peg-clib" >&2
  exit 1
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# The environment of cabal exec exposes every package of the project, and
# GHC links all of them into a library. ghc reads no environment here: it
# gets the package databases of the environment, and the units of the
# build-depends of peg-clib, those of the plan, by their ids.
# shellcheck disable=SC2016
"$cabal" exec -v0 -- sh -c 'cat "$GHC_ENVIRONMENT"' > "$work/environment"
packages="-package-env - -clear-package-db -global-package-db"
for db in $(sed -n 's/^package-db //p' "$work/environment"); do
  packages="$packages -package-db $db"
done
packages="$packages -hide-all-packages"
for p in base bytestring containers peg-grammar peg-lsp peg-runtime text; do
  id=$(sed -n "s/^package-id \($p-[0-9][0-9.]*\(-[0-9a-z]*\)\{0,1\}\)$/\1/p" "$work/environment")
  if [ -z "$id" ] || [ "$(echo "$id" | wc -l)" -ne 1 ]; then
    echo "$0: no single unit of $p in the plan: $id" >&2
    exit 1
  fi
  packages="$packages -package-id $id"
done
ghc() {
  # shellcheck disable=SC2086
  "$cabal" exec -v0 -- ghc -O1 -v0 -threaded -XGHC2021 -XLambdaCase -XOverloadedStrings $packages \
    -i"$pkg/src" -i"$autogen" -I"$pkg/include" "$@" "$pkg/src/Peg/CLib.hs" "$pkg/cbits/peghs.c"
}

rm -rf "$out/include" "$out/lib" "$out/licenses"
mkdir -p "$out/include" "$out/lib/shared" "$out/licenses"
cp "$pkg/include/peghs.h" "$out/include/"
cp LICENSE "$out/LICENSE"
cp "$pkg/README.md" "$out/README.md"

ghc -staticlib -outputdir "$work/static" -o "$out/lib/libpeghs.a"

case "$(uname -s)" in
  Darwin) so=dylib ;;
  *) so=so ;;
esac
shared="$out/lib/shared"
# -flink-rts puts the threaded RTS among the dependencies.
ghc -shared -dynamic -fPIC -flink-rts -outputdir "$work/shared" -o "$shared/libpeghs.$so"

# The libHS* libraries of the closure, copied next to libpeghs, which find
# each other in their directory.
case "$so" in
  so)
    ldd "$shared/libpeghs.$so" | awk '$1 ~ /^libHS/ { print $3 }' | while read -r lib; do
      if [ ! -f "$lib" ]; then
        echo "$0: not found: $lib" >&2
        exit 1
      fi
      cp "$lib" "$shared/"
    done
    for f in "$shared"/*.so; do
      chmod u+w "$f"
      patchelf --set-rpath '$ORIGIN' "$f"
    done
    patchelf --set-soname libpeghs.so "$shared/libpeghs.so"
    ;;
  dylib)
    # The directories where a library looks for @rpath.
    rpaths() { otool -l "$1" | awk '$1 == "cmd" { cmd = $2 } cmd == "LC_RPATH" && $1 == "path" { print $2 }'; }
    # The dependencies of a library that are not in the system.
    deps() { otool -L "$1" | tail -n +2 | awk '{ print $1 }' | grep -v -e '^/usr/lib/' -e '^/System/' || true; }
    # The directories to look for a library of @rpath in: the rpaths of
    # libpeghs, which GHC sets to the directories of the packages, and those
    # of the libraries found.
    rpaths "$shared/libpeghs.dylib" > "$work/dirs"
    find_lib() {
      case "$1" in
        @rpath/*)
          while read -r d; do
            if [ -f "$d/$(basename "$1")" ]; then
              echo "$d/$(basename "$1")"
              return
            fi
          done < "$work/dirs"
          ;;
        /*)
          if [ -f "$1" ]; then
            echo "$1"
            return
          fi
          ;;
      esac
      echo "$0: not found: $1" >&2
      exit 1
    }
    # Copy the closure of the dependencies, and rewrite each reference to
    # @rpath.
    todo="$shared/libpeghs.dylib"
    while [ -n "$todo" ]; do
      next=""
      for f in $todo; do
        for dep in $(deps "$f"); do
          name=$(basename "$dep")
          if [ "$name" = "$(basename "$f")" ]; then continue; fi
          if [ ! -f "$shared/$name" ]; then
            src=$(find_lib "$dep")
            dirname "$src" >> "$work/dirs"
            cp "$src" "$shared/$name"
            chmod u+w "$shared/$name"
            next="$next $shared/$name"
          fi
          if [ "$dep" != "@rpath/$name" ]; then
            install_name_tool -change "$dep" "@rpath/$name" "$f" 2>/dev/null
          fi
        done
      done
      todo=$next
    done
    for f in "$shared"/*.dylib; do
      install_name_tool -id "@rpath/$(basename "$f")" "$f" 2>/dev/null
      for r in $(rpaths "$f"); do
        install_name_tool -delete_rpath "$r" "$f" 2>/dev/null
      done
      install_name_tool -add_rpath @loader_path "$f" 2>/dev/null
      codesign --force --sign - "$f" 2>/dev/null
    done
    ;;
esac

# The licenses of the packages in the libraries: those of GHC's packages
# from its documentation, and that of peg-hs for the packages of peg-hs.
docs=$("$cabal" exec -v0 -- ghc --print-libdir)/../../../share/doc
for f in "$shared"/libHS*; do
  base=$(basename "$f")
  base=${base#libHS}
  base=${base%%-ghc[0-9]*}
  # The name and the version, without the hash of the unit.
  unit=$(echo "$base" | sed -E 's/-([0-9a-f]{4,}|inplace)$//; s/_thr$//')
  case "$unit" in
    peg-*) continue ;;
  esac
  license=$(find "$docs" -path "*/$unit/LICENSE" 2>/dev/null | head -n 1)
  if [ -z "$license" ]; then
    case "$unit" in
      # The RTS is under the license of GHC.
      rts-*) license=$(find "$docs" -path '*/ghc-[0-9]*/LICENSE' | head -n 1) ;;
    esac
  fi
  if [ -z "$license" ]; then
    echo "$0: no license of $unit under $docs" >&2
    exit 1
  fi
  cp "$license" "$out/licenses/$unit.LICENSE"
done
ls "$out/lib" "$shared" "$out/licenses" >&2
