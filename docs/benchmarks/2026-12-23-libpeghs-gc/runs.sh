#!/bin/bash
# runs.sh LABEL BIN ROUNDS: interleaves GC settings
K=${KOKA_LIB:?the lib directory of Koka}
for r in $(seq $3); do for o in "--nonmoving-gc" "--copying-gc"; do
 for m in "lsp $K/std/core/unsafe.kk 200 0" "lsp $K/std/core/hnd.kk 60 0" "batch $(find $K/std -name '*.kk' | sort | tr '\n' ' ')" "batch $K/std/core/unsafe.kk"; do
  echo "$1 $o r$r $(GHCRTS="$o" "$2" $m)"; done; done; done
