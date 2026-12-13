#!/usr/bin/env bash
set -euo pipefail
work=${1:?experiment directory}
here=$(cd -- "$(dirname -- "$0")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
fixed=4b4adc7046a14d18c8eec711f18dbcaa9b059cca
updated=ab091d5f24f10f75b23e1c1c3742e0cb1de9ba70
logs="$work/logs"
mkdir -p "$logs/timings" "$work/src/Golem/Parser"
cp "$here/Golem.hpeg" "$work/Golem.hpeg"
node "$here/fixtures.mjs" "$work/inputs"
(cd "$work/inputs" && shasum -a 256 *.gm) > "$logs/input-sha256.tsv"
{
  uname -a
  ghc-9.10.3 --version
  cabal --version
  grep -m1 'model name' /proc/cpuinfo
  nproc
  head -1 /proc/meminfo
  printf 'fixed %s\nupdated %s\n' "$fixed" "$updated"
} > "$logs/environment.txt"
cabal update > "$logs/cabal-update.log" 2>&1
for version in fixed updated; do
  revision=${!version}
  src="$work/source-$version"
  mkdir -p "$src"
  git -C "$repo" archive "$revision" | tar -xf - -C "$src"
  (cd "$src" && /usr/bin/time -p cabal build -j2 exe:peg-hs) > "$logs/$version-cli-build.log" 2>&1
done
for mode in fixed updated directives; do
  version=$mode
  if [ "$mode" = directives ]; then
    version=updated
    awk '{print} $0 == "%syntax" {print "%nomemo-repeat Text 1\n%nomemo-repeat Ws 1"}' "$here/Golem.hpeg" > "$work/Golem.hpeg"
    grep -Fx '%nomemo-repeat Text 1' "$work/Golem.hpeg" > /dev/null
    grep -Fx '%nomemo-repeat Ws 1' "$work/Golem.hpeg" > /dev/null
  fi
  src="$work/source-$version"
  cli=$(cd "$src" && cabal list-bin exe:peg-hs)
  /usr/bin/time -p "$cli" gen "$work/Golem.hpeg" --Werror --export parseSyntaxRecover --export nameOfSyntaxKind \
    -o "$work/src/Golem/Parser/Generated.hs" > "$logs/$mode-generation.log" 2>&1
  /usr/bin/time -p ghc-9.10.3 --make -j2 -O1 -XGHC2021 -threaded -rtsopts \
    -i"$work/src" -i"$src/packages/peg-runtime/src" -outputdir "$work/obj-$version" \
    "$here/Probe.hs" -o "$work/$mode" > "$logs/$mode-build.log" 2>&1
done
modes=(fixed updated directives)
for size in 10000 100000 1000000; do
  for fixture in normal edited error; do
    for ((rep=1; rep<=3; rep++)); do
      for ((i=0; i<3; i++)); do
        mode=${modes[$(((i + rep - 1) % 3))]}
        stem="$logs/timings/$mode-$size-$fixture-$rep"
        /usr/bin/time -o "$stem.time" -f '%e real %U user %S sys\n%M maxrss_kib' \
          "$work/$mode" parse "$work/inputs/$size-$fixture.gm" +RTS -N1 -A64m -T -s > "$stem.tsv" 2> "$stem.rts"
        awk '/maxrss_kib/ { printf "%.0f maximum resident set size\n", $1*1024; next } { print }' "$stem.time" >> "$stem.rts"
      done
    done
  done
done
node "$here/summarize.mjs" "$logs/timings" > "$logs/samples.tsv"
node "$here/summarize.mjs" "$logs/timings" summary > "$logs/summary.tsv"
for path in "$work"/inputs/*.gm; do
  fixture=$(basename "$path" .gm)
  for mode in "${modes[@]}"; do
    "$work/$mode" verify "$path" +RTS -N1 -A64m > "$work/$mode-$fixture.tree"
    (cd "$work" && shasum -a 256 "$mode-$fixture.tree") >> "$logs/verification.txt"
  done
  cmp "$work/updated-$fixture.tree" "$work/directives-$fixture.tree"
  printf '%s\t' "$fixture" >> "$logs/fixed-vs-updated.tsv"
  if cmp -s "$work/fixed-$fixture.tree" "$work/updated-$fixture.tree"; then
    printf 'same\n' >> "$logs/fixed-vs-updated.tsv"
  else
    printf 'different\n' >> "$logs/fixed-vs-updated.tsv"
    diff -u "$work/fixed-$fixture.tree" "$work/updated-$fixture.tree" | head -60 > "$logs/$fixture-difference.txt" || true
  fi
done
