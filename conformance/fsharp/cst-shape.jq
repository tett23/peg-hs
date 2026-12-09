# The CST shape of ADR 0114: the cst of `peg-hs parse --interpret --format json`
# reduced to the kinds of the rule nodes and their nesting. Ranges, tokens
# (including the whitespace and the comments, which are trivia tokens) and
# labels are dropped.
# Usage: peg-hs parse --interpret --format json GRAMMAR INPUT | jq -c -f cst-shape.jq
def shape: { kind: .kind, children: [ .children[] | select(.type == "rule") | shape ] };
.cst | shape
