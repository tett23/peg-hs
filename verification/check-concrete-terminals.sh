#!/bin/sh
set -eu

scratch=${1:?pass the verification scratch directory}
: "${LEAN_PATH:?set LEAN_PATH to the shared Lean object directory}"

"${CABAL:-cabal}" exec -v0 -- runghc-9.10.3 -iverification -package=peg-grammar -package=mtl \
  verification/ExtractConcreteTerminals.hs \
  packages/peg-grammar/grammar/Peg.hpeg \
  packages/peg-grammar/grammar/PegSyntax.hpeg > "$scratch/ConcreteTables.lean"
[ "$(grep -c '^namespace MetaTerminal[12]$' "$scratch/ConcreteTables.lean")" -eq 2 ]
[ "$(grep -c '^-- counts ' "$scratch/ConcreteTables.lean")" -eq 2 ]
[ "$(grep -c '^def textRules : List Nat := \[' "$scratch/ConcreteTables.lean")" -eq 2 ]
# Root ADR 0141 I5: textRules lists exactly the rules with one alternative, no
# action and a body that is a single unbound $(...). B carries an action, D has
# two alternatives, E binds its capture and C captures nothing.
printf '%s\n' '%module TextRules' 'File <- A B C D E' "A <- \$('a')" \
  "B <- \$('b') { () }" "C <- 'c'" "D <- \$('d') / \$('e')" "E <- x:\$('f')" \
  > "$scratch/TextRules.hpeg"
"${CABAL:-cabal}" exec -v0 -- runghc-9.10.3 -iverification -package=peg-grammar -package=mtl \
  verification/ExtractConcreteTerminals.hs "$scratch/TextRules.hpeg" > "$scratch/TextRules.lean"
grep -qx 'def textRules : List Nat := \[1\]' "$scratch/TextRules.lean" ||
  { echo 'I5: textRules of the small grammar is not [1]' >&2; exit 1; }
(cd verification &&
  lean -DwarningAsError=true -o "$scratch/ConcreteTerminal.olean" ConcreteTerminal.lean &&
  lean -DwarningAsError=true -o "$scratch/TerminalCursor.olean" TerminalCursor.lean &&
  lean -DwarningAsError=true -o "$scratch/Utf8Terminals.olean" Utf8Terminals.lean &&
  lean -DwarningAsError=true -o "$scratch/ConcreteTerminalBody.olean" ConcreteTerminalBody.lean &&
  lean -DwarningAsError=true -o "$scratch/LabeledConcreteBody.olean" LabeledConcreteBody.lean &&
  lean -DwarningAsError=true -o "$scratch/EnvironmentEval.olean" EnvironmentEval.lean &&
  lean -DwarningAsError=true -o "$scratch/CaptureWindow.olean" CaptureWindow.lean &&
  lean -DwarningAsError=true -o "$scratch/EnvironmentFuel.olean" EnvironmentFuel.lean &&
  lean -DwarningAsError=true -o "$scratch/EnvironmentDerivation.olean" EnvironmentDerivation.lean &&
  lean -DwarningAsError=true -o "$scratch/EnvironmentDepth.olean" EnvironmentDepth.lean &&
  lean -DwarningAsError=true -R "$scratch" -o "$scratch/ConcreteTables.olean" "$scratch/ConcreteTables.lean" &&
  lean -DwarningAsError=true -o "$scratch/EnvironmentActual.olean" EnvironmentActual.lean)

"${CABAL:-cabal}" exec -v0 -- runghc-9.10.3 -package=peg-runtime verification/CheckUtf8Runtime.hs
