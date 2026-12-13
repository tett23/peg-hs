#!/usr/bin/env bash
set -euo pipefail
work=${1:?experiment work directory}
platform=${2:-ci}
here=$(cd -- "$(dirname -- "$0")" && pwd)
logs="$work/logs"
mkdir -p "$logs" "$work/inputs" "$work/src/Golem/Parser" "$work/obj"
node "$here/fixtures.mjs" "$work/inputs"
(cd "$work/inputs" && shasum -a 256 *.gm) > "$logs/input-sha256.tsv"
shasum -a 256 "$here/Golem.hpeg" > "$logs/grammar-sha256.txt"
{
  uname -a
  ghc-9.10.3 --version
  cabal --version
  node --version
  date -u
  uptime
  if [ -r /proc/cpuinfo ]; then
    grep -m1 'model name' /proc/cpuinfo
    nproc
    head -1 /proc/meminfo
    cat /proc/pressure/{cpu,memory}
  else
    sw_vers
    sysctl hw.memsize hw.ncpu machdep.cpu.brand_string
  fi
} > "$logs/environment.txt"
repo=$(git -C "$here" rev-parse --show-toplevel 2>/dev/null || true)
head=065acb7a41519cef63b27c309d51e6300533590d
if [ -n "${PEG_SOURCE:-}" ]; then
  source="$PEG_SOURCE"
  cli="${PEG_CLI:?supply the peg-hs executable}"
else
  source="$work/source"
  mkdir -p "$source"
  git -C "$repo" archive "$head" | tar -xf - -C "$source"
  (
    cd "$source"
    cabal update
    cabal build -j2 exe:peg-hs
  ) > "$logs/cli-build.log" 2>&1
  cli=$(cd "$source" && cabal list-bin exe:peg-hs)
fi
printf '%s\n' "$head" > "$logs/peg-hs-revision.txt"
"$cli" gen "$here/Golem.hpeg" --Werror --export parseSyntaxRecover --export nameOfSyntaxKind -o "$work/Generated.hs" > "$logs/generation.log" 2>&1
ln -sf "$here/Probe.hs" "$work/Probe.hs"
modes=(head text ws blocks hot other all)
if [ "$platform" = ci-pair ]; then modes=(head textws); fi
for mode in "${modes[@]}"; do
  node "$here/subset.mjs" "$mode" "$work/Generated.hs" "$work/src/Golem/Parser/Generated.hs" > "$logs/$mode-repetitions.tsv"
  /usr/bin/time -p ghc-9.10.3 --make -j2 -O1 -XGHC2021 -threaded -rtsopts \
    -i"$work/src" -i"$source/packages/peg-runtime/src" -outputdir "$work/obj" \
    "$work/Probe.hs" -o "$work/$mode" > "$logs/$mode-build.log" 2>&1
done
exec bash "$here/measure.sh" "$work" "$platform"
