# The CST shape of ADR 0114: the cst of `peg-hs parse --interpret --format json`, reduced to
# the kinds of the rule nodes and their nesting. Ranges, tokens, whitespace and comments are dropped.
def shape: {kind: .kind, children: [.children[] | select(.type == "rule") | shape]};
.cst | shape
