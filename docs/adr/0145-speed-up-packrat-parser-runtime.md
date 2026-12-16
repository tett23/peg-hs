# ADR 0145: Packrat パーサランタイムの継続渡し化とメモ表構造の改善で解析を高速化する

Status: accepted-pending

## 文脈

`peg-hs` の生成パーサとインタプリタは、`Peg.Runtime.Internal` が提供するモナド `P r s a` とメモ表によって、Packrat 解析、制限付き左再帰（[ADR 0024](0024-discard-seed-dependents-only.md)）、および構文エラー回復（[ADR 0021](0021-error-recovery.md)）を実行する。
しかし現在の実装では、すべてのパーサ結合ごとに結果ボックス `Res a` がヒープへ割り当てられ、メモ表の `IntMap` 更新と規則呼び出しごとの複数の `STRef` 操作が重なり、解析時間の大半をガベージコレクション（GC）が占めている。

## 調査した事項

### ベンチマークとプロファイルの実測

`/tmp/peg-hs-bench/logs/bench.tsv` の計測では、large JSON（入力 861,683 B、構文木サイズ 2,747,263）の `parse` フェーズの中央値は 9,194.2 ms（累積割り当て約 2.92 GB、GC 時間 6,680.2 ms）であった。
同様に、large PEG（入力 508,440 B、構文木サイズ 786,721）の `parse` フェーズの中央値は 3,852.7 ms（累積割り当て約 2.23 GB、GC 時間 2,562.0 ms）であった。
また、単発の RTS 計測ログ（`rts-json-large-parse.log` および `rts-peg-large-parse.log`）では、実行時間の生産性（Productivity）がそれぞれ 31.0% と 31.2% にとどまり、全体の約 69% が GC に費やされていた。

GHC プロファイル（`prof-json-medium-parse.prof` 総時間 2.34 s / 総割り当て 1.27 GB、`prof-peg-medium-parse.prof` 総時間 5.80 s / 総割り当て 2.56 GB）から、主要なボトルネックが次の 4 点に集中していることを確認した。

1. `P` の `(>>=)` と補助ラムダ群（`Internal.hs:417-421`）: JSON で時間 13.5%（割り当て 6.3%）、PEG で時間 26.5%（割り当て 9.5%）を占める。`newtype P r s a = P { unP :: Ctx r s -> Int -> ST s (Res a) }` が結合のたびに `Ok j x` や `Fail` をヒープに割り当てていることが原因である。
2. `evalBody`（`Internal.hs:793-809`）: JSON で時間 18.5%、PEG で時間 17.6% を占める。規則呼び出しごとに `ctxFail`、`ctxDeps`、`ctxErrors` の 3 つの `STRef` を読み書きし、さらに `memo`（`:876`）や `suffixes`（`:1040`）の呼び出し元で `T.pack rawName` が評価されうる構造になっている。
3. `memo`（`Internal.hs:861-876`）と `RepTable` / `repSlot`（`:990-1028`）: `memo` と `repSlot` の `IntMap` 検索と挿入が JSON で割り当て 21.3%、PEG で割り当て 20.8% を占める。オフセットをキーとする `IM.insert` ごとにパトリシア木のノードが割り当てられ、`RepTable` ではさらに `Entry Any` の `unsafeCoerce` を伴う。
4. `saveErrors` / `newErrors`（`Internal.hs:646-649, 812-816`）および `Peg.Runtime.Syntax.build.go`（`Syntax.hs:375-378`）: エラー保存と差分の取得が JSON で時間 5.0%（PEG で 3.3%）、`build.go` の `++` によるリスト連結が JSON で割り当て 5.5% を占める。

### 論文知見と設計の指針

Packrat パーサの高速化に関する文献では、いくつかの相補的な手法が確立されている。
Ford (2002) が示した通り Packrat 解析はメモ表により線形時間を保証するが、すべての非終端記号や位置に対する無差別なメモ化は定数倍の空間と時間のコストを招く。
Medeiros & Ierusalimschy (2008) および Redziejowski (2007) は、バックトラック距離が局所的である性質や表構造の簡素化によりメモ化のオーバーヘッドを抑える手法を示し、Mizushima et al. (2010) は 1 回しか参照されない位置や繰り返し内部のメモ化を省く選択的メモ化を定式化した（本リポジトリでも [ADR 0129](0129-selectively-disable-repetition-memoisation.md) で一部を導入済み）。
さらに Kuramitsu (2015) は、木構造の辞書ではなく固定サイズ配列、チャンク構造、または弾性表を用いることでキャッシュ局所性と割り当て効率を大幅に改善できることを示している。

### Lean 形式検証との整合境界

`verification/ExtractRuntimeCore.hs` と `verification/RuntimeCore.lean` を確認したところ、`ExtractRuntimeCore.hs`（`:80-112`）は `Peg.Runtime.Internal` のソースコードから `Res a`、`P r s a`、`Entry a`、`Table s a`、`ArgTable s k a` のデータ宣言と主要関数の定義を行単位の辞書で照合し、Lean へ直接翻訳している。
そのため、`Internal.hs` のモナド表現やメモ表の型を変更すると、既存の辞書が一致せず `verification/check.sh` が停止する。
したがって、ランタイムの内部表現を変更する際は、`ExtractRuntimeCore.hs` の翻訳辞書、`RuntimeCore.lean` の語彙、`RuntimeCoreProof.lean`（および `SelfHostedTranslatedProof.lean`）の証明を同じ仕様のもとで整合させる必要がある。

## 実装すること

### 1. 2 継続 CPS によるモナド表現の置き換え

`P r s a` を、成功継続、通常失敗継続、およびラベル送出継続（または失敗と送出を統合した失敗継続）を受け取る CPS 表現へ変更する。
これにより、`(>>=)`、`fmap`、`pure`、`choice` における中間 `Res a` ボックスの生成とパターンマッチの分岐をなくし、クロージャとヒープ割り当てを削減する。

### 2. `evalBody` と規則名および状態更新の軽量化

`memo`、`memoLR`、`memoArg`、`nomemo`、`suffixes`、`iteration` に渡される規則名は、毎回 `T.pack` を走らせないよう呼び出し側または CAF で共有する形に整理する。
`evalBody` 内では、成長ループが動作していない通常時（`ctxDepth == 0`）の `ctxDeps` 読み書きと空集合チェックを省き、`cfgRecover` が偽のときの `saveErrors` / `newErrors` のオーバーヘッドを最小化する。

### 3. メモ表のチャンク配列化

`Table s a` と `RepTable s` の内部表現を、木ノードを毎回割り当てる `Data.IntMap` から、オフセットを上位インデックスと下位インデックスに分割して参照するチャンク配列（例として固定サイズブロックの `SmallMutableArray` 配列）または動的配列へ置き換える。
これにより、オフセット `i` に対する参照と挿入の割り当てやポインタ追跡を減らし、同時に全入力長にわたるランダムアクセスと線形時間の保証を保つ。
引数付きテーブル（`ArgTable s k a`、`RepArgTable s k`）および成長ループの取消処理は、チャンク配列上のスロット操作として同じ仕様で実装する。

### 4. 構文木構築 `build.go` の改善

`packages/peg-runtime/src/Peg/Runtime/Syntax.hs:375-378` の `build.go` における `gap ++ ... ++ go xe xs` のリスト連結を、差分リストまたは末尾再帰のアキュムレータ形式へ書き換え、中間コンスセルの割り当てを削減する。

### 5. Lean モデルおよび抽出器の更新

`P r s a` の CPS 表現とチャンク配列型のメモ表に対して、`verification/RuntimeCore.lean` の拡張的モデル（メモ表を `Nat -> Option (Entry α)` とみなす抽象化）を保ちつつ、`verification/ExtractRuntimeCore.hs` の宣言照合と翻訳辞書を更新し、`verification/check.sh` の全証明を再検証して通す。

## 実装しないこと

生成パーサの外部公開 API（`parse`、`parseSyntax`、`parseSyntaxRecover`、`runParser` など）の型シグネチャやエラー型は変更しない。
制限付き左再帰の成長規則（[ADR 0024](0024-discard-seed-dependents-only.md)）やエラー回復の意味論（[ADR 0021](0021-error-recovery.md)）は変更しない。
衝突時に古いエントリを上書きして失う固定長リングバッファ方式（最悪計算量の線形時間保証を失う方式）は採用しない。

## 型とデータ構造

`P r s a` の CPS 表現およびチャンク配列メモ表の型構成は次の形を採る。

```haskell
newtype P r s a = P
  { unP
      :: forall b
       . Ctx r s
      -> Int
      -> (Int -> a -> ST s b)
      -- ^ success continuation: next offset and value
      -> ST s b
      -- ^ failure continuation (ordinary Fail)
      -> (Int -> Text -> Maybe Text -> ST s b)
      -- ^ throw continuation (labelled failure)
      -> ST s b
  }
```

`Table s a` は固定ブロックサイズ（例として 64 または 128 要素）の `SmallMutableArray` をチャンクとして保持し、入力バイト長に応じたチャンク配列の添字で `O(1)` に近いアクセスを行う。
未割り当てチャンクは遅延確保し、入力サイズに対して疎にしか使われない規則のメモリ消費を抑える。

## 不変条件

- `I1`: 任意の文法（左再帰、引数付き規則、順序付き選択、繰り返し、`%nomemo`、ラベル送出を含む）と任意の入力について、本変更後のランタイムが返す `AST`、`SyntaxNode`、`ParseError`、および `SyntaxError` 一覧は、変更前の実装と完全に一致する。
- `I2`: `cfgCount` が有効なときに記録される `Stats`（規則評価回数、メモ登録数、依存破棄後の残存数）は、変更前の実装と完全に一致する。
- `I3`: メモ化が有効（`cfgMemo = True`）かつ左再帰のない文法において、各 `(規則, オフセット)` の本体評価回数は高々 1 回であり、バックトラックによる指数時間爆発を起こさない。
- `I4`: Lean 形式検証（`verification/check.sh`）のすべての証明義務が `sorry` なしで通る。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空入力および 1 文字入力 | 結果、位置、エラー期待集合が変更前と一致する | I1, I2 |
| チャンク境界（例: 64 B、65 B）をまたぐオフセットでメモ化が起きる入力 | チャンク跨ぎの参照、挿入、削除が正しく動き、結果と統計が一致する | I1, I2, I3 |
| 直接と間接の左再帰と成長ループ内の依存破棄が起きる入力 | 最長一致とエラー回復結果が変更前と一致する | I1, I2 |
| 最悪ケースのバックトラックを誘発する選択を含む文法と入力 | 同一 `(規則, オフセット)` の評価回数が 1 回以下にとどまる | I3 |
| Lean 形式検証スイート（`verification/check.sh`） | 抽出と全定理の証明がエラーと `sorry` なしで完了する | I4 |

## 受けいれ条件

- `A1`: 既存の `peg-runtime`、`peg-grammar`、`peg-codegen`、`peg-cli`、`peg-lsp` の全テストスイートおよび `verification/check.sh` が通る。
- `A2`: 同一環境（`peg-hs-bench`）で、`json`（large、861,683 B）および `peg`（large、508,440 B）の `parse` フェーズの中央値時間と累積割り当て量が、現行値（`json large`: 9,194.2 ms / 2.92 GB、`peg large`: 3,852.7 ms / 2.23 GB）に対してそれぞれ時間 50% 以上短縮（1/2 以下）かつ割り当て 50% 以上削減される。
- `A3`: `docs/budgets.md` の既存予算（言語サーバーの編集レイテンシ `<= 16 ms`）が悪化せず満たされる。

## テスト設計

実装前に以下のテストと検証手順を用意し、各段階の変更ごとに確認する。

- `peg-runtime` と `peg-codegen` の既存テストおよびファズテストを基準とし、`ADR 0145 I1: runtime refactor preserves parse, recovery, and stats` として境界入力（空入力、チャンク境界オフセット、直接左再帰、間接左再帰、引数付き規則、ラベル送出、回復モード）の比較テストを追加する。
- `peg-runtime` に `ADR 0145 I2: Stats counts match baseline under cfgCount` を追加し、成長ループによる依存破棄後の残存エントリ数と評価回数が一致することを確かめる。
- `peg-runtime` に `ADR 0145 I3: memoised non-LR rule evaluates at most once per offset` を追加し、深いバックトラックを含む入力で `statsEvaluations` が入力長に対して線形であることを確かめる。
- `I4` は `verification/check.sh` を実行し、終了コード 0 かつ `sorry` 警告がないことで確かめる。
- `A2` は `peg-hs-bench single json large parse 5` および `peg-hs-bench single peg large parse 5` を実装前後で実行し、比較結果を `docs/benchmarks/` に記録する。
- `A3` は `scripts/lsp-budget.sh diagnostics` および `scripts/lsp-budget.sh semantic-tokens` を実行して `<= 16 ms` を確かめる。

## トレードオフ

2 継続 CPS 化とチャンク配列メモ表の導入により、中間ボックスの割り当てと `IntMap` 木ノードの生成が消え、GC 負荷と実時間が大きく改善する。
一方で、ランタイムの `P` 型とメモ表の実装が複雑になり、`ExtractRuntimeCore.hs` と Lean の証明も同時に更新する必要がある。
段階 1（CPS 化）、段階 2（`evalBody` 軽量化）、段階 3（メモ表チャンク化）、段階 4（`build.go` 改善）を順に実装し、各段階でベンチマーク、テスト、および Lean 検証を回すことでリスクを局所化する。

## 参考文献

- Bryan Ford. 2002. Packrat Parsing: Simple, Powerful, Lazy, Linear Time. ICFP 2002.
- Sérgio Medeiros and Roberto Ierusalimschy. 2008. A Parsing Machine for PEGs. DLS 2008.
- Roman R. Redziejowski. 2007. Parsing Expression Grammar as a Primitive Recursive-Descent Parser with Backtracking. Fundamenta Informaticae 79(3-4).
- Kota Mizushima, Atusi Maeda, and Yoshinori Yamaguchi. 2010. Packrat Parsers Can Handle Practical Grammars in Mostly Constant Space. PASTE 2010.
- Kimio Kuramitsu. 2015. Elastic Memoization for Packrat Parsing. SLE 2015.
- [ADR 0021](0021-error-recovery.md)
- [ADR 0024](0024-discard-seed-dependents-only.md)
- [ADR 0122](0122-memoise-repetitions.md)
- [ADR 0129](0129-selectively-disable-repetition-memoisation.md)
- [ADR 0142](0142-model-repetition-tables-in-the-runtime-core.md)
- [ADR 0144](0144-direct-cbor-encoding-from-green-tree.md)
