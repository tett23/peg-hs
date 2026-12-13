#!/usr/bin/env bash
set -euo pipefail
work=${1:?experiment directory}
here=$(cd -- "$(dirname -- "$0")" && pwd)
memo="$here/../golem-memo"
repo=$(git -C "$here" rev-parse --show-toplevel)
peg=8055e5245e04b30c2816655c107c3db7c48cfa36
fixed=4b4adc7046a14d18c8eec711f18dbcaa9b059cca
golem=f0da5465ac0d62cce52f6be0b2050be5e6034333
mkdir -p "$work"/{source,source-fixed,logs,obj,obj-fixed} "$work/src/Golem/"{Parser,Syntax}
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
  printf 'fixed peg-hs %s\n' "$fixed"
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
git -C "$repo" archive "$fixed" | tar -xf - -C "$work/source-fixed"
(cd "$work/source-fixed" && /usr/bin/time -p cabal build -j2 exe:peg-hs) > "$logs/fixed-cli-build.log" 2>&1
old_cli=$(cd "$work/source-fixed" && cabal list-bin exe:peg-hs)
for mode in original green; do
  cp "$work/Convert-$mode.hs" "$work/src/Golem/Parser/Convert.hs"
  /usr/bin/time -p ghc-9.10.3 --make -j2 -O1 -XGHC2021 -XDerivingStrategies -XLambdaCase -XOverloadedStrings -threaded -rtsopts \
    -i"$work/src" -i"$runtime" -outputdir "$work/obj" "$here/ProbeCst.hs" -o "$work/$mode" > "$logs/$mode-build.log" 2>&1
done
/usr/bin/time -p "$old_cli" gen "$memo/Golem.hpeg" --Werror --export parseSyntaxRecover --export nameOfSyntaxKind \
  -o "$work/src/Golem/Parser/Generated.hs" > "$logs/fixed-generation.log" 2>&1
cp "$work/Convert-original.hs" "$work/src/Golem/Parser/Convert.hs"
/usr/bin/time -p ghc-9.10.3 --make -j2 -O1 -XGHC2021 -XDerivingStrategies -XLambdaCase -XOverloadedStrings -threaded -rtsopts \
  -i"$work/src" -i"$work/source-fixed/packages/peg-runtime/src" -outputdir "$work/obj-fixed" "$here/ProbeCst.hs" -o "$work/fixed" > "$logs/fixed-build.log" 2>&1
modes=(fixed original green)
for input in 100000-edited 1000000-normal 1000000-edited 1000000-error; do
  for rep in 1 2 3 4 5; do
    for i in 0 1 2; do
      mode=${modes[$(((i+rep-1)%3))]}
      stem="$logs/$mode-$input-convert-$rep"
      /usr/bin/time -o "$stem.time" -f '%e real %U user %S sys\n%M maxrss_kib' \
        "$work/$mode" convert "$work/inputs/$input.gm" +RTS -N1 -A64m -T -s > "$stem.tsv" 2> "$stem.rts"
      awk '/maxrss_kib/ { printf "%.0f maximum resident set size\n", $1*1024; next } { print }' "$stem.time" >> "$stem.rts"
    done
  done
done
for f in "$work"/inputs/*.gm; do
  name=$(basename "$f" .gm)
  for mode in "${modes[@]}"; do
    "$work/$mode" verify-cst "$f" +RTS -N1 -A64m > "$work/$mode-$name.tree"
    (cd "$work" && shasum -a 256 "$mode-$name.tree") >> "$logs/verification.txt"
  done
  cmp "$work/fixed-$name.tree" "$work/original-$name.tree"
  cmp "$work/fixed-$name.tree" "$work/green-$name.tree"
done
node "$memo/summarize.mjs" "$logs" > "$work/samples.tsv"
node "$memo/summarize.mjs" "$logs" summary > "$work/summary.tsv"
mv "$work/"{samples,summary}.tsv "$logs/"
