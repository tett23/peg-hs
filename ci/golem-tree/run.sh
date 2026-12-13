#!/usr/bin/env bash
set -euo pipefail
work=${1:?experiment directory}
here=$(cd -- "$(dirname -- "$0")" && pwd)
memo="$here/../golem-memo"
repo=$(git -C "$here" rev-parse --show-toplevel)
peg=8055e5245e04b30c2816655c107c3db7c48cfa36
golem=f0da5465ac0d62cce52f6be0b2050be5e6034333
mkdir -p "$work"/{source,logs,obj} "$work/src/Golem/"{Parser,Syntax}
logs="$work/logs"
{
  uname -a
  ghc-9.10.3 --version
  cabal --version
  grep -m1 'model name' /proc/cpuinfo
  nproc
  head -1 /proc/meminfo
  uptime
  printf 'peg-hs %s\nGolem converter %s\n' "$peg" "$golem"
} > "$logs/environment.txt"
git -C "$repo" archive "$peg" | tar -xf - -C "$work/source"
(
  cd "$work/source"
  cabal update
  cabal build -j2 exe:peg-hs
) > "$logs/cli-build.log" 2>&1
cli=$(cd "$work/source" && cabal list-bin exe:peg-hs)
awk '{print} $0 == "%syntax" {print "%nomemo-repeat Text 1\n%nomemo-repeat Ws 1"}' "$memo/Golem.hpeg" > "$work/Golem.hpeg"
grep -Fx '%nomemo-repeat Text 1' "$work/Golem.hpeg" > /dev/null
grep -Fx '%nomemo-repeat Ws 1' "$work/Golem.hpeg" > /dev/null
"$cli" gen "$work/Golem.hpeg" --Werror --export parseSyntaxRecover --export nameOfSyntaxKind -o "$work/src/Golem/Parser/Generated.hs" > "$logs/generation.log" 2>&1
node "$memo/fixtures.mjs" "$work/inputs"
(cd "$work/inputs" && shasum -a 256 *.gm) > "$logs/input-sha256.tsv"
fetch() {
  local path=$1 destination=$2 hash=$3
  curl --fail --silent --show-error --retry 3 --location \
    "https://raw.githubusercontent.com/tett23/golem/$golem/$path" -o "$destination"
  test "$(git hash-object "$destination")" = "$hash"
  printf '%s %s\n' "$hash" "$path" >> "$logs/golem-sources.txt"
}
fetch modules/golem-parser/src/Golem/Parser/Convert.hs "$work/Convert-original.hs" 158fc62981b3de62fe16fae2883c47225e021f81
fetch modules/golem-parser/src/Golem/Parser/CST.hs "$work/src/Golem/Parser/CST.hs" 63972f5c397dbd40bafc808f8377fe9a477912a7
fetch modules/golem-syntax/src/Golem/Syntax/Span.hs "$work/src/Golem/Syntax/Span.hs" 37bf5f357ba5b952cdde945202b9f55b49005956
runtime="$work/source/packages/peg-runtime/src"
node "$here/prepare.mjs" "$runtime/Peg/Runtime/Syntax.hs" "$work/Convert-original.hs" "$work/Convert-green.hs"
for mode in original green; do
  cp "$work/Convert-$mode.hs" "$work/src/Golem/Parser/Convert.hs"
  ghc-9.10.3 --make -j2 -O1 -XGHC2021 -XDerivingStrategies -XLambdaCase -XOverloadedStrings -threaded -rtsopts \
    -i"$work/src" -i"$runtime" -outputdir "$work/obj" "$here/ProbeCst.hs" -o "$work/$mode" > "$logs/$mode-build.log" 2>&1
done
for n in 100000 1000000; do
  for rep in 1 2 3 4 5 6 7; do
    if (( rep % 2 == 0 )); then modes=(green original); else modes=(original green); fi
    for mode in "${modes[@]}"; do
      stem="$logs/$mode-$n-edited-convert-$rep"
      /usr/bin/time -o "$stem.time" -f '%e real %U user %S sys\n%M maxrss_kib' \
        "$work/$mode" convert "$work/inputs/$n-edited.gm" +RTS -N1 -A64m -T -s > "$stem.tsv" 2> "$stem.rts"
      awk '/maxrss_kib/ { printf "%.0f maximum resident set size\n", $1*1024; next } { print }' "$stem.time" >> "$stem.rts"
    done
  done
done
for f in "$work"/inputs/10000*.gm "$work/inputs/editing-eof.gm" "$work/inputs/1000000-error.gm"; do
  name=$(basename "$f" .gm)
  for mode in original green; do "$work/$mode" verify-cst "$f" +RTS -N1 -A64m > "$work/$mode-$name.tree"; done
  cmp "$work/original-$name.tree" "$work/green-$name.tree"
  (cd "$work" && shasum -a 256 "original-$name.tree" "green-$name.tree") >> "$logs/verification.txt"
done
node "$memo/summarize.mjs" "$logs" > "$work/samples.tsv"
node "$memo/summarize.mjs" "$logs" summary > "$work/summary.tsv"
mv "$work/"{samples,summary}.tsv "$logs/"
