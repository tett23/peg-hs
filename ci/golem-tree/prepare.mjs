import {readFileSync,writeFileSync} from 'node:fs';

const [runtime, original, converted] = process.argv.slice(2);
let syntax = readFileSync(runtime, 'utf8');
if (syntax.split('  , syntaxKind\n').length !== 2) throw new Error('unexpected Syntax export list');
syntax = syntax.replace('  , syntaxKind\n', '  , syntaxKind\n  , syntaxGreen\n')
  .replace('-- | The kind of a node.', '-- | The position-independent tree of a node.\nsyntaxGreen :: SyntaxNode -> GreenNode\nsyntaxGreen = snGreen\n\n-- | The kind of a node.');
if (!syntax.includes('syntaxGreen = snGreen')) throw new Error('missing accessor');
writeFileSync(runtime, syntax);
const source = readFileSync(original, 'utf8');
const start = source.indexOf('convert :: P.SyntaxNode -> Node');
if (start < 0 || !source.includes('P.syntaxChildrenWithTokens')) throw new Error('unexpected public Convert.hs');
writeFileSync(converted, source.slice(0,start) + `convert :: P.SyntaxNode -> Node
convert root
  | nameOfSyntaxKind (P.greenNodeKind green) == "File" = node NFile (children green)
  | otherwise = node NFile (element (P.GreenNodeElement green))
  where
    green = P.syntaxGreen root
    children n = concatMap (element . snd) (P.greenNodeChildren n)
    element = \\case
      P.GreenTokenElement t -> [token (kindForToken (nameOfSyntaxKind (P.greenTokenKind t))) (P.greenTokenText t)]
      P.GreenNodeElement m ->
        let name = nameOfSyntaxKind (P.greenNodeKind m)
         in case kindForRule name of
              Just k -> [ElemNode (node k (children m))]
              Nothing -> children m
`);
