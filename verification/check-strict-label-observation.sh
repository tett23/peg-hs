#!/bin/sh
set -eu

cd "$(dirname "$0")"
if [ "$#" -eq 0 ]; then
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT HUP INT TERM
else
  work=$(cd "$1" && pwd)
fi

export LEAN_PATH="$work"
lean -DwarningAsError=true -o "$work/StrictLabelObservation.olean" StrictLabelObservation.lean
lean -DwarningAsError=true StrictLabelObservationTest.lean
printf '%s\n' 'ADR 0131: 9 Lean boundary checks, 3 theorems with no axioms'

cd ..
mkdir -p "$work/probe-obj"
ghc-9.10.3 -O1 -XGHC2021 -XDerivingStrategies -XOverloadedStrings -XLambdaCase \
  -ipackages/peg-grammar/src -ipackages/peg-runtime/src \
  -outputdir "$work/probe-obj" -o "$work/probe" verification/StrictLabelObservationProbe.hs >/dev/null
"$work/probe"
