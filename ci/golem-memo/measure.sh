#!/usr/bin/env bash
set -euo pipefail
work=${1:?experiment work directory}
platform=${2:?ci or mac}
here=$(cd -- "$(dirname -- "$0")" && pwd)
logs="$work/logs"
mkdir -p "$logs"/{timings,gc}
run() {
  local stem=$1 mode=$2 file=$3
  shift 3
  if [ "$platform" != mac ]; then
    /usr/bin/time -o "$stem.time" -f '%e real %U user %S sys\n%M maxrss_kib' \
      "$work/$mode" parse "$work/inputs/$file.gm" +RTS -N1 -T "$@" > "$stem.tsv" 2> "$stem.rts"
    awk '/maxrss_kib/ { printf "%.0f maximum resident set size\n", $1*1024; next } { print }' "$stem.time" >> "$stem.rts"
  else
    /usr/bin/time -l "$work/$mode" parse "$work/inputs/$file.gm" +RTS -N1 -T "$@" > "$stem.tsv" 2> "$stem.rts"
  fi
}
modes=(head text ws blocks hot other all)
repeat=5
if [ "$platform" = mac ]; then
  # Cross-check the original macOS memory gap on the normal million-character input.
  sizes=(1000000)
  modes=(head hot other all)
  repeat=2
elif [ "$platform" = ci-pair ]; then
  sizes=(1000000)
  modes=(head textws)
else
  sizes=(10000 100000 1000000)
fi
for size in "${sizes[@]}"; do
  for ((rep=1; rep<=repeat; rep++)); do
    for ((i=0; i<${#modes[@]}; i++)); do
      mode=${modes[$(((i+rep-1)%${#modes[@]}))]}
      run "$logs/timings/$mode-$size-normal-$rep" "$mode" "$size-normal" -A64m -s
    done
  done
done
if [ "$platform" = ci ]; then
  for case_name in edited error; do
    for rep in 1 2 3; do
      if [ "$rep" = 2 ]; then versions=(all text head); else versions=(head text all); fi
      for mode in "${versions[@]}"; do
        run "$logs/timings/$mode-1000000-$case_name-$rep" "$mode" "1000000-$case_name" -A64m -s
      done
    done
  done
fi
gc_modes=(head hot other all)
if [ "$platform" = ci-pair ]; then gc_modes=(head textws); fi
for nursery in 64m 8m; do
  for mode in "${gc_modes[@]}"; do
    run "$logs/gc/$mode-A$nursery" "$mode" 1000000-normal "-A$nursery" -S
  done
done
for case_name in 10000-normal 10000-edited 10000-error editing-eof 1000000-normal; do
  for mode in "${modes[@]}"; do
    "$work/$mode" verify "$work/inputs/$case_name.gm" +RTS -N1 -A64m > "$work/$mode-$case_name.tree"
    cmp "$work/head-$case_name.tree" "$work/$mode-$case_name.tree"
    (cd "$work" && shasum -a 256 "$mode-$case_name.tree") >> "$logs/verification.txt"
  done
done
node "$here/summarize.mjs" "$logs/timings" > "$logs/samples.tsv"
node "$here/summarize.mjs" "$logs/timings" summary > "$logs/summary.tsv"
