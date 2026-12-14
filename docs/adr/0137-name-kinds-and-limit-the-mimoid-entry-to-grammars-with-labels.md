# ADR 0137: mimoid の経路の入口に種類の名前の関数を渡し、ラベルを持つ文法に限る

Status: accepted-pending

## 文脈

[ADR 0136](0136-compile-generated-parsers-with-mimoid.md) は、生成したパーサーを mimoid でコンパイルする経路を置くと決めた。
その入口の `Peg.Runtime.Entry.parseCborCst` は、生成したモジュールの `parseSyntaxRecover` と文法の種類の名前を受け取り、libpeghs の `PEGHS_CBOR_CST` と同じ CBOR を返す。
また不変条件 `I2` は、`%syntax` を持つどの文法でも、この値が libpeghs と同じバイト列であることを求める。

[ADR 0136](0136-compile-generated-parsers-with-mimoid.md) の実装で、この二つの決定のままでは実装できないことが分かった。
一つ目は入口の型で、二つ目は対象の文法の範囲である。
この ADR は、その二点だけを [ADR 0136](0136-compile-generated-parsers-with-mimoid.md) から変える。

## 調査した事項

調べたのは、[ADR 0135](0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md) の実装（peg-hs `6b6ffd9`）の上で [ADR 0136](0136-compile-generated-parsers-with-mimoid.md) を実装したブランチ `feat/adr-0136-mimoid-path` である。

### 入口に渡す種類の名前

CST の CBOR は、節と字句のそれぞれに種類の名前を持つ。
生成したモジュールは、その名前を `nameOfSyntaxKind :: SyntaxKind -> Text` で返す（`packages/peg-runtime/src/Peg/Runtime/Syntax.hs` の 29 行の注記）。
[ADR 0136](0136-compile-generated-parsers-with-mimoid.md) の型は種類の名前を `Text` の一つとして受け取るので、節ごとに違う名前を書けず、libpeghs と同じバイト列にならない。

### `parseSyntaxRecover` を生成する文法

`peg-hs gen` は、`parseSyntaxRecover` をラベルを持つ文法にだけ生成する。
`packages/peg-codegen/src/Peg/Codegen.hs` の 392 行で、復帰の入口を作る条件が `isRecovering g || optRecoverEntries opts` であり、`isRecovering` はラベルの一覧が空でないことである（691 行から 692 行）。
`peg-hs gen` は `optRecoverEntries` を偽にして呼ぶ。

`packages/peg-codegen/test/fixtures/` と `packages/peg-clib/test/grammars/` で `%syntax` を持つ 14 の文法のうち、7 つ（Syntax、RunsSyntax、TemplatesSyntax、UnicodeSyntax、UnitActionsSyntax、UnitsSyntax、UntypedSyntax）はラベルを持たない。
この 7 つからは `parseSyntaxRecover` が生成されないので、入口の束縛を作れない。
Emet の文法はラベルを持ち、生成できた。

## 実装すること

### 入口の型

`parseCborCst` の 2 番目の引数を、種類の名前の `Text` から、生成したモジュールの `nameOfSyntaxKind` を受け取る関数に変える。
文法ごとの束縛のモジュールは、`parseSyntaxRecover` と `nameOfSyntaxKind` を渡す。

### 対象の文法

mimoid の経路の対象を、`%syntax` とラベルの両方を持つ文法に限る。
`scripts/build-mimoid-parser.sh` は、ラベルを持たない文法を渡されたとき、その理由を書いて 0 でない値で終わる。
`scripts/test-entry-parity.sh` は、ラベルを持たない文法を `skip` と書いて飛ばし、失敗にしない。

## 実装しないこと

- `peg-hs gen` に、ラベルを持たない文法でも復帰の入口を作るオプションは足さない。最初の利用者の Emet の文法はラベルを持つので、要るときに別の ADR で扱う。
- [ADR 0136](0136-compile-generated-parsers-with-mimoid.md) のほかの決定（手順、MCOR、CI の扱い、mimoid に足りないもの）は変えない。

## 型とデータ構造

```haskell
-- | Parse UTF-8 bytes with a parser generated with %syntax and labels, into
-- the CBOR of PEGHS_CBOR_CST: 0 without syntax errors, 1 with them, 2 for
-- invalid UTF-8.
parseCborCst
  :: (Text -> (SyntaxNode, [SyntaxError]))
  -- ^ parseSyntaxRecover of the generated module
  -> (SyntaxKind -> Text)
  -- ^ nameOfSyntaxKind of the generated module
  -> ByteString
  -> (Int, ByteString)
```

## 不変条件

[ADR 0136](0136-compile-generated-parsers-with-mimoid.md) の `I1` と `I2` の「`%syntax` を持つどの文法」を、「`%syntax` とラベルを持つどの文法」に読み替える。
次の不変条件を足す。

- `I1`: `%syntax` を持ちラベルを持たない文法では、`scripts/test-entry-parity.sh` はその文法を `skip` と書き、終了の値を変えない。
- `I2`: `%syntax` を持ちラベルを持たない文法を `scripts/build-mimoid-parser.sh` に渡すと、ラベルが要ることを標準エラー出力に書き、0 でない値で終わる。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| ラベルを持つ `%syntax` の文法（RecoverLeft など） | 比べて、同じバイト列なら `ok` | [ADR 0136](0136-compile-generated-parsers-with-mimoid.md) の I2 |
| ラベルを持たない `%syntax` の文法（Syntax など） | `skip`、終了の値は 0 | I1 |
| ラベルを持たない `%syntax` の文法を `build-mimoid-parser.sh` に渡す | ラベルが要るという文を出し、0 でない値で終わる | I2 |
| 種類の名前が複数ある文書 | 各節の種類の名前が libpeghs と同じ | [ADR 0136](0136-compile-generated-parsers-with-mimoid.md) の I2 |

## 受けいれ条件

- `A1`: `scripts/test-entry-parity.sh` が 0 で終わり、ラベルを持つ 7 つの文法の全ての入力で `ok` を出す。

## テスト設計

`ADR 0137 I1: ...` は `scripts/test-entry-parity.sh` の中の文法ごとの行とし、ラベルを持たない文法で `skip` を出すことを確かめる。
`ADR 0137 I2: ...` は、ラベルを持たない fixtures の文法を `build-mimoid-parser.sh` に渡し、終了の値と標準エラー出力を確かめるシェルの試験とする。
種類の名前の行は、[ADR 0136](0136-compile-generated-parsers-with-mimoid.md) の `I2` の試験が複数の種類を持つ入力を含むことで確かめる。

## トレードオフ

`peg-hs gen` に復帰の入口を作るオプションを足せば、ラベルを持たない文法も対象にできる。
しかし、それは生成器の公開の振る舞いを変える決定であり、今の利用者には要らない。
対象を限るほうが変更が小さく、後でオプションを足しても、この ADR の決定と矛盾しない。

## 参考文献

- [ADR 0135](0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md)
- [ADR 0136](0136-compile-generated-parsers-with-mimoid.md)
- peg-hs `6b6ffd9`、`packages/peg-codegen/src/Peg/Codegen.hs`（392 行、691 行から 692 行）、`packages/peg-runtime/src/Peg/Runtime/Syntax.hs`（29 行）
