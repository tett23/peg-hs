# ADR 0125: 記法の構文木の変種を、取り込みで `.hpeg` だけで書く

Status: superseded-pending [{"part":"ファイルの分け方","by":["docs/adr/0132-keep-file-and-topitem-in-the-root-grammars.md"],"kind":"replace"}]

## 文脈

`.hpeg` の記法の文法は、二つのパーサーの元になる。

- `packages/peg-grammar/grammar/Peg.hpeg` から、既定の記法のパーサー `SelfHosted.hs` を作る。型付きの値を返す。
- 構文木の変種 `grammar/PegSyntax.hpeg` から、`fmt` と LSP が使う、構文木を返すパーサーを作る。

変種は `.hpeg` のファイルとしては書かれていない。
`scripts/regen-fixtures.sh` が、`Peg.hpeg` に sed をかけ、`grammar/SyntaxVariant.txt` を末尾に足して作る。
そのため、変種の中身を知るには、sed の式と `.txt` のファイルを合わせて読む必要がある。
[ADR 0124](0124-generate-highlighting-definitions.md) の検討で、メンテナーは、文法を `.hpeg` のファイルだけで完結させることを望んだ。

[ADR 0092](0092-import-rules-from-other-grammars.md) は、ほかのファイルの規則を取り込む `%import` と `%library` を決め、このリポジトリの文法をライブラリに分けることを後の判断に回した (0092:209)。
この ADR は、記法の文法の規則をライブラリに分け、`Peg.hpeg` と `PegSyntax.hpeg` を、それを取り込む二つの根の文法にする。

## 調査した事項

調べたのは origin/main の 48c538d である。

### 今の変種の作り方

- `regen-fixtures.sh` は、`Peg.hpeg` から `SelfHosted.hs` を生成する (:16)。
- 同じスクリプトは、`Peg.hpeg` の `%module Peg.Grammar.SelfHosted` を `%module Peg.Grammar.SelfHostedSyntax` に、`TopItem <- TopOne Ws` を `TopItem <- &. (TopOne ^topitem) Ws` に sed で置き換え、`SyntaxVariant.txt` を足して `PegSyntax.hpeg` を作る (:19-21)。
- `SyntaxVariant.txt` は 65 行で、`%syntax`、`%token`、`%trivia`、`%inline`、`%safe`、`%recover` を持つ。冒頭の注釈は「ここから下は構文木の変種（grammar/PegSyntax.hpeg）にだけ加わる」と書く (SyntaxVariant.txt:2)。
- 変種を分けるのは、構文木の入口が型付きの値の入口より約 65% 遅く、既定のパーサーには使わないためである ([ADR 0032](0032-grammar-formatter.md):30-31)。

### `Peg.hpeg` の形

- `Peg.hpeg` は 359 行である。
- `%module` (:9) と、`%safe` などのディレクティブを持つ。
- verbatim ブロックを :68-147 に持つ。6 行の `import` と、`here`、`firstChar` などの補助関数を含む。
- `TopItem <- TopOne Ws` (:153) が、二つの文法で違う唯一の規則である ([ADR 0092](0092-import-rules-from-other-grammars.md):14-15 は、二つのファイルが 59 個の規則名を共有すると書く)。

### `%import` の決まり ([ADR 0092](0092-import-rules-from-other-grammars.md))

- ライブラリに書けるのは、`%library`、コメント、規則だけである。ほかのディレクティブと verbatim ブロックは書けない (0092:115)。
- 根の文法のディレクティブ (`%start`、`%entry`、`%nomemo`、`%token`、`%trivia`、`%inline`、`%recover`) は、取り込んだ規則を名指しできる (0092:109)。
- 根の文法がライブラリの規則を同じ名前で定義し直すことはできない。一つの規則だけが違うときは、その規則を根の文法に置き、残りをライブラリにする (0092:204)。
- 生成では、根の文法の規則、ライブラリの規則を `%import` の順に並べてから、検査と生成にかける (0092:134)。

### 証明の検査が読むもの

[ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md) の検査は、`Peg.hpeg` と `PegSyntax.hpeg` のファイルそのものと、生成した `SelfHosted.hs` の字面を読む。
`git grep -l 'Peg.hpeg\|PegSyntax.hpeg' origin/main -- verification` は 24 ファイルを返す (`ConcreteFileCertificates.lean`、`FileTops.lean`、`CheckItemSources.lean`、`Boundary.hs`、`check-file-items.sh` など)。
`ConcreteFileCertificates.lean` は「The first TopItem of Peg.hpeg consumes 193 characters」と、ファイルの中の文字の数に頼っている。

### 確かめていない事柄

- 規則の並びが変わったとき、生成した `SelfHosted.hs` の字面がどれだけ変わるか。0092:134 から、ライブラリの規則は根の文法の規則の後に並ぶので、字面は変わると推測する。

## 実装すること

### ファイルの分け方

`packages/peg-grammar/grammar/` を次の三つの `.hpeg` にする。

- `PegRules.hpeg`: `%library` を書き、`Peg.hpeg` の規則のうち `TopItem` のほかの全てを置く。
- `Peg.hpeg`: 根の文法。`%module Peg.Grammar.SelfHosted`、今の `Peg.hpeg` のディレクティブ、verbatim ブロック、`%import PegRules.hpeg`、`TopItem <- TopOne Ws` を置く。
- `PegSyntax.hpeg`: 根の文法。`%module Peg.Grammar.SelfHostedSyntax`、今の `Peg.hpeg` のディレクティブ、`SyntaxVariant.txt` のディレクティブ、verbatim ブロック、`%import PegRules.hpeg`、`TopItem <- &. (TopOne ^topitem) Ws` を置く。

`PegSyntax.hpeg` は、生成物から、手で書くソースになる。
`SyntaxVariant.txt` と、`regen-fixtures.sh` の sed と連結の行を消す。

### verbatim ブロックの補助関数

ライブラリは verbatim ブロックを持てないので、二つの根の文法がそれぞれ verbatim ブロックを持つ。
同じ補助関数を二つのファイルに写さないために、補助関数を Haskell のモジュール `Peg.Grammar.SelfHostedSupport` に移す。
二つの根の文法の verbatim ブロックは、`import` の行だけにする。
[ADR 0092](0092-import-rules-from-other-grammars.md) も、補助関数を普通の Haskell のモジュールに置くことを勧めている (0092:120)。

### 二つの根の文法の重複

二つの根の文法は、`%safe` などのディレクティブと `import` の行を、それぞれ書く。
写しのずれは、次の検査で防ぐ。

- `PegSyntax.hpeg` のディレクティブの集まりは、`%module` を除いて、`Peg.hpeg` のディレクティブの集まりを含む。

### [ADR 0124](0124-generate-highlighting-definitions.md) との関係

[ADR 0124](0124-generate-highlighting-definitions.md) は、`%highlight` を `Peg.hpeg` に書く。
この ADR の後は、`%highlight` は根の文法の `Peg.hpeg` に書き、取り込んだ `PegRules.hpeg` の規則を名指しする。
そのため、根の文法のディレクティブが取り込んだ規則を名指しできる一覧 (0092:109) に、`%highlight` を足す。採択のときに、[ADR 0092](0092-import-rules-from-other-grammars.md) のステータスに、この一覧への補足を記録する。
二つの ADR は、どちらを先に実装してもよい。

### 文書

記法の解説の二つの版に、`%highlight` を名指しできるディレクティブの一覧に足したことを書く。
`SyntaxVariant.txt` を読む `packages/peg-codegen/test/Main.hs:554` のテストと、`packages/peg-grammar/peg-grammar.cabal:25` の行を、新しいファイルに合わせて直す。

## 実装しないこと

- `conformance/bench/JsonSyntax.hpeg` と `PegCounted` を作る sed (regen-fixtures.sh:94、:118) を、取り込みに替えること。`Json.hpeg` は適合性の文法で、この ADR の範囲の外にある。
- `%import` の決まりを広げること (ライブラリのディレクティブ、verbatim ブロック、規則の上書き)。`%highlight` を名指しの一覧に足すことだけを行う。
- 記法そのものの変更。

## 不変条件

- I1: リポジトリの全ての `.hpeg` のファイルについて、分けた後の `Peg.hpeg` から生成したパーサーの結果は、分ける前のものと同じである。
- I2: リポジトリの全ての `.hpeg` のファイルについて、分けた後の `PegSyntax.hpeg` から生成したパーサーの構文木と、`peg-hs fmt` の出力は、分ける前のものと同じである。
- I3: `git ls-files` は `SyntaxVariant.txt` を含まず、`regen-fixtures.sh` は `PegSyntax.hpeg` を書き出さない。
- I4: `PegSyntax.hpeg` のディレクティブの集まりは、`%module` を除いて、`Peg.hpeg` のディレクティブの集まりを含む。
- I5: `%highlight` は、根の文法から取り込んだ規則を名指しでき、ライブラリに書くとエラーになる。

境界の入力は次のとおりである。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空の `.hpeg` | 分ける前と同じ結果 | I1, I2 |
| `TopItem` の回復が働く誤りを含む `.hpeg` | 分ける前と同じ構文木と回復 | I2 |
| リポジトリの全ての `.hpeg` | 分ける前と同じ結果 | I1, I2 |
| `Peg.hpeg` にだけ `%safe` を一つ足す | I4 の検査が失敗する | I4 |
| `Peg.hpeg` に `%highlight Comment comment` | 受けいれる | I5 |
| `PegRules.hpeg` に `%highlight Comment comment` | ライブラリのエラー | I5 |

## 受けいれ条件

- A1: 分けた後に、今あるテスト (自己記述のパーサーと生成物の比較、`fmt`、LSP) が全て通る。
- A2: [ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md) の検査 (`verification/check.sh` と nightly の証明) を、分けた後のファイルに合わせて直し、通す。

## テスト設計

- T1 (I1、I2): 分ける前の `SelfHosted.hs` と `SelfHostedSyntax.hs` をテストの比較の元として一時に残し、リポジトリの全ての `.hpeg` で、結果と構文木と `fmt` の出力を比べる。比べ終えたら、比較の元を消す。
- T2 (I3): CI で `git ls-files` と `regen-fixtures.sh` の中身を確かめる。
- T3 (I4): `Peg.hpeg` と `PegSyntax.hpeg` のディレクティブを読み、集まりを比べるテストを足す。
- T4 (I5): peg-grammar のテストで、境界の表の `%highlight` の二行を確かめる。名前は `ADR 0125 I5: ...` の形にする。

テストを先に書き、実装の前に失敗することを確かめる。

## トレードオフ

- 二つの根の文法が、ディレクティブと `import` の行を写しで持つ。I4 の検査で、`Peg.hpeg` にあるものが変種から落ちることは防げるが、変種だけにあるものの正しさは防げない。
- 生成した `SelfHosted.hs` の字面と `Peg.hpeg` のファイルが変わるので、[ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md) の検査の 24 ファイルの多くを直す必要がある。証明の作業は止めているので、実装はその再開に合わせる必要がある。採択するなら `accepted-pending` とし、証明の作業と順を決めてから実装する。
- 補助関数を Haskell のモジュールに移すと、`SelfHosted.hs` の verbatim の部分が短くなる代わりに、モジュールが一つ増える。

## 参考文献

- [ADR 0032](0032-grammar-formatter.md)、[ADR 0092](0092-import-rules-from-other-grammars.md)、[ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md)、[ADR 0124](0124-generate-highlighting-definitions.md)
