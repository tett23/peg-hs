# ADR 0143: 自己記述文法のハイライト生成に向けて字句規則と TextMate 変換を拡張する

Status: accepted-pending

## 文脈

[ADR 0124](0124-generate-highlighting-definitions.md) は、`.hpeg` の文法から TextMate と tree-sitter のハイライト定義を生成する仕組みを定め、最初の適用対象を自己記述の文法 `packages/peg-grammar/grammar/Peg.hpeg` とした。
同 ADR の適用手順は、ステップ 2 で一文字の述語規則に ASCII の文字クラスを前置し、ステップ 3 で `%highlight` を付け、足りない字句が見つかればステップ 5 より先に進まず新しい ADR で直すと定めている。

しかし、`Peg.hpeg` にステップ 2 とステップ 3 を試したところ、TextMate 変換と `--format ranges` の両方で複数の失敗が生じた。
さらに、ディレクティブ名や演算子などの多くのトークンが `Peg.hpeg` 上で独立した規則になっておらず、`%highlight` を付ける対象が不足していた。

この ADR は、[ADR 0124](0124-generate-highlighting-definitions.md) を置き換えるのではなく補完する。
ここで定める `Peg.hpeg` の字句規則の整理と TextMate 変換の拡張を実装したうえで、[ADR 0124](0124-generate-highlighting-definitions.md) のステップ 5 以降へ進む。

## 調査した事項

調べたのは `main` の `17050db` と、同コミットでビルドした `peg-hs highlight` の実行結果である。

### ステップ 2 と 3 の実測結果

`Peg.hpeg` の末尾に `Comment`、`Verbatim`、`Lit1`、`Lit2`、`ClassLit`、`Action`、`Ident`、`Constructor`、`Binding` の `%highlight` を足して実行した結果を次に示す。

- そのまま `peg-hs highlight --format textmate` を実行すると、`Ident`、`Constructor`、`Binding` が `no successful match consumes a character` で失敗した。
- ステップ 2 のとおり `IdentStart`（175 行目）に `[A-Za-z_]` を、`IdentChar`（177 行目）に `[A-Za-z0-9_']` を前置して再実行すると、tree-sitter 出力は成功したが、TextMate 出力では `Ident`、`Constructor`、`Binding` が `match may read across a line boundary` で失敗した。
- 同じ実行で、`Comment` は `match may read across a line boundary` で失敗し、`Lit1`、`Lit2`、`ClassLit`、`Action` は `a labelled failure could select a different alternative or end a repetition` で失敗した。
- `--format ranges` に `[a-z]` を与えると、`ClassLit` は一切一致せず、中の `a` と `z` だけが `variable`（`Ident`）として出力された。

### 失敗の原因

`Peg.hpeg` と `HighlightDefinition.hs` と `HighlightTextMate.hs` を照合し、失敗の原因を五つ特定した。

1. `readsAcrossLine` が失敗する枝の `.` を改行跨ぎと判定している。
   `IdentStart` に `[A-Za-z_]` を前置しても、二番目の選択肢 `c:$. &{ isIdentStart (firstChar c) }` は近似式で `Sequence [Anything, Never]` となる。
   `HighlightTextMate.hs:172-199` の `readsAcrossLine` は `Never` の後続を見ずに `Anything` 単体で `True` を返すため、ASCII 識別子も TextMate で拒否される。
2. 改行の否定に `\r` が抜けている。
   `HighlightTextMate.hs:194-197` の `readsAcrossLine` は、`.` の前に `\n` と `\r` の両方を拒む先読みを要求する。
   `Peg.hpeg` の `Comment`（168 行目）、`Lit1`（296 行目）、`Lit2`（298 行目）、`ClassChar`（310 行目）は `\n` だけを拒み `\r` を拒んでいない。
3. 意味述語が `ClassLit` と `\u{...}` エスケープの近似式を空にしている。
   `ClassItem`（`Peg.hpeg:307`）は `&{ nonEmptyRanges s }` を持ち、`EscapeBody`（`Peg.hpeg:303`）は `&{ validHex h }` を持つ。
   `HighlightDefinition.hs:182` は非否定文脈の `EPred` を `Never` に近似するため、`[a-z]` や `\u{41}` を含む文字列が一致しなくなる。
4. `labelSafe` と `recognizeRegions` が単一行リテラルと埋め込みを拒んでいる。
   `Lit1` と `Lit2` は内部に `Escape`（`^escape`、`^ubrace`、`^uclose`、`^uescape`）を持ち、`ClassLit` は内部に `(!']') ^emptyclass` と `^range` を持ち、`Action` は内部に `HsString`（`^hsstring`）と `HsChar`（`^hschar`）を持つ。
   `HighlightTextMate.hs:153-170` の `labelSafe` は、繰り返しや先行選択肢の内部にある `Label` を、失敗後の他選択肢や閉じ区切りが成立しうるかを調べずに一律で拒否している。
   加えて、`HighlightDefinition.hs:201-204` の `recognizeRegions` は `Lit1` と `Lit2` も行をまたぐ `Region` とみなすため、単一行の `match` として変換されない。
5. `HighlightEmbed` が入れ子括弧を持つ本体を許していない。
   `HighlightTextMate.hs:60-65` は `HighlightEmbed` に対して `guardedCharacter`（`(!closing .)` 1 パターン）を要求する。
   `Action`（`Peg.hpeg:314`）の本体 `ActionCode` は入れ子の `{ ... }`（`HsNested`）と文字列（`HsString`）と文字リテラル（`HsChar`）を含むため、`the embedded body may change which closing delimiter matches` で拒否される。

### 未分離の字句規則

`Peg.hpeg` では、コメント、識別子、文字列、文字クラス、アクション、verbatim 以外の字句が構文規則に直接書かれており、`%highlight` を付ける規則名がない。
対象となるのは、ディレクティブ名（`Directive` 184 行目）、`::` と `<-`（`Declaration` 189 から 190 行目）、`/`（`MoreAlt` 218 行目）、`&`、`!`、`$`（`PrefixE` 244 から 248 行目）、`^` とラベル名（`LabelPart` 255 行目）、`*`、`+`、`?`（`PostOp` 266 行目）、`.`（`Primary` 272 行目）、`@` と構築子名（`Constructor` 225 行目）、区切り記号の `(`、`)`、`<`、`>`、`,` である。

## 実装すること

### `Peg.hpeg` の字句規則の書き換えと分離

パーサーの受理言語、戻り値、エラーラベルの位置と種類を変えずに、`Peg.hpeg` を次のとおり改める。

1. **改行ガードへの `\r` 追加**:
   `Comment`（168 行目）、`Lit1`（296 行目）、`Lit2`（298 行目）、`ClassChar`（310 行目）の否定先読みに `\r` を加え、`![\r\n] .`、`!['\\\r\n] .`、`!["\\\r\n] .`、`![\]\\\r\n] .` にする。
2. **Unicode エスケープの純粋 PEG 選択肢の前置**:
   `EscapeBody`（303 行目）の `'u'` 枝で、`(&{ validHex h })` を通る 1 桁から 5 桁の 16 進数と `0x10FFFF` 以下の 6 桁の 16 進数の選択肢を、述語付きの既存選択肢の前に置く。
3. **文字クラスの字句規則の分離**:
   `&{ nonEmptyRanges s }` を含まない字句規則 `ClassToken <- '[' (!']') (ClassChar ('-' !']' ClassChar)?)* ']'` を定義し、`%highlight ClassToken string` を付ける。
   `ClassLit` の構文規則と `^emptyclass`、`^range`、`^class` のエラー報告はそのまま保つ。
4. **不足している字句規則の切り出し**:
   次の規則を独立させ、既存の構文規則から参照するか、字句の接頭辞または接尾辞で一意に区別できる規則に `%highlight` を付ける。
   `Ident` より長い接頭辞を持つ `DirectiveName`、`Binding`、`LabelTok`、`ConstructorTok` は、`%highlight` の順で `Ident` より前に置く。

| 規則名 | 定義の形 | 種類 |
| --- | --- | --- |
| `Comment` | `'#' (![\r\n] .)*` | `comment` |
| `DirectiveName` | `'%' ('nomemo-repeat' !IdentChar / Ident ^ident)` | `keyword` |
| `Verbatim` | 既存の規則 | `embed haskell` |
| `Action` | 既存の規則 | `embed haskell` |
| `Lit1` | `'\'' (Escape / !['\\\r\n] .)* ('\'' ^literal)` | `string` |
| `Lit2` | `'"' (Escape / !["\\\r\n] .)* ('"' ^literal)` | `string` |
| `ClassToken` | `'[' (!']') (ClassChar ('-' !']' ClassChar)?)* ']'` | `string` |
| `DefOp` | `'<-' / '::'` | `operator` |
| `ChoiceOp` | `'/'` | `operator` |
| `PrefixOp` | `'&' / '!' / '$'` | `operator` |
| `RepeatOp` | `[*+?]` | `operator` |
| `AnyTok` | `'.'` | `constant` |
| `LabelTok` | `'^' Ident` | `constant` |
| `ConstructorTok` | `'@' Ident` | `type` |
| `PunctTok` | `[(),<>:]` | `punctuation` |
| `Binding` | 既存の規則（`Ident ':' !':'`） | `variable` |
| `Ident` | 既存の規則（[ADR 0124](0124-generate-highlighting-definitions.md) ステップ 2 適用後） | `variable` |

`Directive`（184 行目）は `DirectiveName` を使う形に改め、既存の `^ident` ラベルの位置と `TDirective` の値を保つ。
`HsIdent`（359 行目）にも `IdentChar` と同様に ASCII の文字クラス `[A-Za-z0-9_]` を前置する。

### `HighlightDefinition` と `HighlightTextMate` の拡張

1. **失敗確定の枝を `readsAcrossLine` から除く**:
   `HighlightTextMate.hs` の `readsAcrossLine` で、`Sequence` や `Choice` の部分式が `Never` を含み成功しえない場合（`potential` の結果が `(False, False)` の場合）は、その枝が改行を跨がないものとして `False` を返す。
2. **単一行の囲みを `match` に保つ**:
   `HighlightDefinition.hs` の `recognizeRegions` で、`HighlightEmbed` 以外の囲みについて本体 `body` が改行を消費しえない場合は `Region` に変換せず、単一行の `match` 式として扱う。
3. **後続が成立しえない `Label` を `labelSafe` で許す**:
   [ADR 0130](0130-limit-textmate-equivalence-to-supported-inputs.md) の「ラベル付き失敗を通常の不一致に置き換えても同じ候補の別の選択肢への進み方が変わらない場合に変換する」に基づき、`labelSafe` を拡張する。
   繰り返し `Star` や選択 `Choice` の内部で `Label` が失敗したとき、その位置から残りの選択肢と後続の式がいずれも必ず失敗する構造（`Lit1` と `Lit2` の `Escape`、および `ClassToken` の `Escape` など）は安全と判定して変換を許す。
4. **`HighlightEmbed` での入れ子括弧と文字列のスキップ**:
   `HighlightTextMate.hs` の `HighlightEmbed` 変換で、`body` が `guardedCharacter` 単一でない場合でも、`body` の選択肢が閉じ区切りを破壊しない入れ子 `Region`（`HsNested` の括弧対など）や文字列と文字リテラル（`HsString`、`HsChar`）と安全に閉じ文字を否定する文字の並びで構成されていれば変換を許す。
   生成する TextMate の `patterns` には、それらの入れ子 `Region` と文字列および文字リテラルのパターンを先に並べ、最後に `{ "include": "source.<言語>" }` を置く。
   入れ子 `Region` 内部にも同じ `patterns` を適用し、入れ子の `{ ... }` や `"}"` で外側の `Action` の `end: "}"` が閉じないようにする。

### 付随する更新

`Peg.hpeg` の変更に伴い、`scripts/regen-fixtures.sh` で `SelfHosted.hs`、`SelfHostedSyntax.hs`、`SelfHostedNoLabels.hs` を再生成し、`verification/` の Lean 証明（`check-file-items.sh` など）を更新する。
これらが完了した後、[ADR 0124](0124-generate-highlighting-definitions.md) のステップ 5 以降へ進む。

## 実装しないこと

- `HighlightDefinition.hs` における一般的な意味述語 `EPred` の近似規則（非否定文脈では `Never`、否定文脈では成功）の撤廃。
- 構文文脈に依存する色分け（規則定義の左辺と参照の区別など）。
- `PredCode`（`&{ ... }` と `!{ ... }` の中身）への `embed haskell` の適用（[ADR 0124](0124-generate-highlighting-definitions.md) の対象外）。

## 不変条件

- I1: 失敗が確定する枝（`potential` が `(False, False)` の式）に含まれる `Anything` は、`readsAcrossLine` で改行跨ぎのエラーを起こさない。
- I2: `Comment`、`Lit1`、`Lit2`、`ClassToken`、`Ident`、`DirectiveName`、`DefOp`、`ChoiceOp`、`PrefixOp`、`RepeatOp`、`AnyTok`、`LabelTok`、`ConstructorTok`、`PunctTok`、`Binding`、`Verbatim`、`Action` を含む `Peg.hpeg` に対して、`peg-hs highlight --format textmate` と `--format tree-sitter` がエラーなしで定義を生成する。
- I3: 改行を含まない `Lit1`、`Lit2`、`ClassToken` の入力および `Escape` の不正入力について、生成した TextMate 文法と `--format ranges` の出力範囲と種類が一致する。
- I4: 入れ子の `{ ... }` と文字列リテラル内の `}` を含む `Action`（例：`{ case x of { "}" -> 1 } }`）について、生成した TextMate 文法と `--format ranges` の埋め込み範囲が一致する。
- I5: 改行ガードの追加、字句規則の分離、`%highlight` の追加を行った `Peg.hpeg` で、既存の自己記述パーサーのテストと構文木およびエラーメッセージのテストが変更前と同じ結果を返す。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| `IdentStart <- [A-Za-z_] / c:$. &{ p c }` | TextMate 変換が成功し ASCII 識別子に一致する | I1 |
| 書き換え後の `Peg.hpeg` 全体 | `--format textmate` と `--format tree-sitter` が終了コード 0 で生成する | I2 |
| `'\q'`（不正なエスケープ）と `'\u{41}'` | `'\q'` は文字列として一致せず、`'\u{41}'` は `string` になる | I3 |
| `[a-z]` と `[a-z`（閉じ欠如） | `[a-z]` は `string` になり、閉じのない `[a-z` は `string` にならない | I3 |
| `{ case x of { "}" -> 1 } }` | `Action` 全体が一つの `embed:haskell` として閉じずに一致する | I4 |
| `Peg.hpeg` 自身を自己記述パーサーで解析 | 既存の AST、構文木、診断メッセージが一致する | I5 |

## 受けいれ条件

- A1: `Peg.hpeg` に `%highlight` を付けた状態で `peg-hs highlight --format textmate` と `peg-hs highlight --format tree-sitter` がエラーなく成功し、既存の Haskell テストと `verification/` の検査が通る。
- A2: `vscode-textmate` を用いた検査で、`Peg.hpeg` 自身および境界入力に対して TextMate 出力と `--format ranges` の出力が一致する。

## テスト設計

- I1 の単体テストとして、ASCII 選択肢の後に `c:$. &{ ... }` を持つ規則の TextMate 変換が成功することを `packages/peg-grammar/test/` で確かめる。
- I2 と A1 の統合テストとして、拡張後の `Peg.hpeg` に対する `peg-hs highlight --format textmate` と `--format tree-sitter` の成功、ならびに自己記述パーサーの既存テスト群の通過を確かめる。
- I3、I4、A2 の等価性テストとして、`vscode-textmate` と `vscode-oniguruma` を使い、`\u{41}`、不正エスケープ `'\q'`、`[a-z]`、閉じ欠如の文字列と文字クラス、入れ子 `{}` と `"}"` を含む `Action` について、`--format ranges` の範囲および種類と一致することを確かめる。
- I5 の回帰テストとして、書き換え前後の `Peg.hpeg` が同じ入力列に対して同じ AST と同じエラーラベルおよび位置を返すことを確かめる。

## トレードオフ

`ClassLit` から述語を除いた `ClassToken` を別に置くことで、`HighlightDefinition` の意味述語モデル（[ADR 0124](0124-generate-highlighting-definitions.md)）を複雑にせずに `[a-z]` をハイライトできる。
一方で、`ClassLit` と `ClassToken` の定義が並ぶため、将来文字クラスの構文を変えるときは両方を保つ必要があるが、共通の `ClassChar` を使うことで乖離を抑えられる。

`HighlightTextMate` に `HighlightEmbed` 用の入れ子パターン展開と安全な `Label` の許容を追加すると変換器は少し複雑になるが、手書きの `hpeg.tmLanguage.json` と同等の正確さを生成物だけで達成できる。

## 参考文献

- [ADR 0124: hpeg から TextMate と tree-sitter のハイライトの定義を生成する](0124-generate-highlighting-definitions.md)
- [ADR 0130: ハイライトを生成するときの一致条件を明確にする](0130-limit-textmate-equivalence-to-supported-inputs.md)
- `packages/peg-grammar/grammar/Peg.hpeg`
- `packages/peg-grammar/src/Peg/Grammar/HighlightDefinition.hs`
- `packages/peg-grammar/src/Peg/Grammar/HighlightTextMate.hs`
