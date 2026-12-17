# ADR 0149: 軽量葉規則の無メモ化、メモ表のウィンドウ解放、および構文木構築の一段化で解析常駐量を削減する

Status: accepted-pending

## 文脈

[ADR 0145](0145-speed-up-packrat-parser-runtime.md) により、パーサモナド `P r s a` のアンボックス化 2 継続表現とチャンク配列メモ表 `ChunkTable` が導入され、large JSON の `parse` 中央値は 9,194.173 ms から 1,568.012 ms（`-A64m` 環境）へ短縮した。
しかし、[2026-12-18 のボトルネック調査](../benchmarks/2026-12-18-post-adr0145-bottleneck.md) では、`parse` 段が全体時間の 73.4%（`json large`）から 90.1%（`peg large`）を占めており、依然として最大のボトルネックになっている。

特に深刻な問題は、`parse` 段における巨大なライブヒープ常駐量と、それに起因するガベージコレクション（GC）の経過時間である。
`-A64m` 環境における `json large / parse` では、経過時間 1,568.012 ms のうち 1,262.729 ms（80.5%）を GC が占め、最大ヒープ常駐量は 418,099,072 B（約 418 MiB）に達している。
同様に `peg large / parse` でも、経過時間 1,129.620 ms のうち 760.318 ms（67.3%）を GC が占め、最大ヒープ常駐量は 215,231,416 B（約 215 MiB）に上る。

## 調査した事項

### プロファイルと実行時コストの要因

[2026-12-18 のボトルネック調査](../benchmarks/2026-12-18-post-adr0145-bottleneck.md) のプロファイル（`json medium parse` および `peg medium parse`）とソースコードから、高常駐量と割り当ての主要因を 3 点特定した。

第一に、文字単位の軽量な規則まで無差別にメモ化され、大量のチャンク配列が確保されている点である。
`packages/peg-grammar/src/Peg/Grammar/Check.hs:128-134` の `ruleMemoisation` は、`%nomemo` 指定、引数の有無、および左再帰の有無のみを判定しており、リテラルや文字クラスだけを消費する単純規則もすべて `Memoised` に分類する。
そのため、`conformance/bench/Conformance/Bench/JsonRecover.hs:1021-1038` の `peg'rule'Unit`（割り当て 5.5%）や `:1140-1154` の `peg'rule'Hex`、`peg'rule'Ws`（割り当て 3.1%）などが `PegRt.memo` で包まれ、両文法で `newSmallArray.\`（`packages/peg-runtime/src/Peg/Runtime/Internal.hs:976-979`）が総割り当ての 6.1% を占めている。

第二に、`ChunkTable` が一度確保したチャンクを解析終了まで解放せず、ライブ常駐量を押し上げている点である。
`packages/peg-runtime/src/Peg/Runtime/Internal.hs:986-1030` の `ChunkTable` は、32 要素（`chunkSize = 32`）の `SmallMutableArray` と 32 ビット存在ビットマップの組をオフセット上位インデックスごとに保持する。
しかし、解析が進んでバックトラックの起点より先へ確定した後も古いチャンクと `Entry` への参照が配列に残り続けるため、`Gen 1` のライブヒープが入力サイズに比例して増大する。

第三に、`Peg.Runtime.Syntax` の二段階構文木構築が大量の一時オブジェクトと中間配列を割り当てている点である。
`packages/peg-runtime/src/Peg/Runtime/Syntax.hs:348-391` の `build` は、解析中に `Child` 木を構築した後に `go`（`:378-381`）で `(l, goEl x) : go xe e xs` の再帰的リスト構築と `gap` トークン生成を行う。
この `build.go` は `json medium parse` で総割り当ての 16.5%（`peg medium parse` で 3.2%）を占めており、2,747,263 要素の構文木に対して多量のコンスセルと `Child` ノードを保持する原因になっている。

### 文献知見

Packrat パーサのメモリ常駐量削減については、以下の文献知見が適用できる。
Mizushima et al. (2010) は、1 回しか参照されない規則やバックトラックを誘発しない決定的な葉規則のメモ化を省く選択的メモ化により、線形時間を保ちつつメモ表の空間コストを大幅に削減できることを示した。
また、Redziejowski (2007) は実用的な PEG 文法でバックトラック距離が局所的に収まる性質を示し、Kuramitsu (2015) は Elastic Sliding Window によってバックトラックウィンドウから外れた古いメモ表エントリを解放および再利用する手法を定式化した。

### Lean 形式検証との整合境界

`verification/ExtractRuntimeCore.hs:112-113, 692, 743` は `Table`、`ArgTable`、および `chunkLookupRes#` の定義や呼び出し箇所を辞書照合して Lean へ抽出している。
そのため、`ChunkTable` の内部操作や `memo` 周辺の実装を変更する場合は、`ExtractRuntimeCore.hs` の翻訳辞書と `verification/RuntimeCore.lean` のモデルをあわせて更新し、`verification/check.sh` を通す必要がある。

## 実装すること

### 1. 軽量葉規則の静的判定による自動無メモ化

`Peg.Grammar.Check.ruleMemoisation`（`Check.hs:128-134`）を拡張し、`%nomemo` が明示されていない規則であっても、静的に安全かつ軽量と判定できる葉規則を `NotMemoised` に分類する。
自動無メモ化の対象は、引数を取らず、左再帰および相互再帰に参加せず、本体が非終端記号の呼び出しを含まない（または単一の選択分岐内でリテラル、文字クラス、任意文字、およびそれらの単純連接や繰り返しのみで構成され、バックトラックによる指数的再評価を起こさない）規則とする。
この判定は `Peg.Codegen` と `Peg.Grammar.Interpret` の双方が共有する `ruleMemoisation` で行うため、生成コードとインタプリタの評価方針は一致を保つ。

既存の `%nomemo` および `%nomemo-repeat`（[ADR 0122](0122-memoise-repetitions.md)）の指定は優先して維持し、自動無メモ化の対象外となった規則や繰り返しは従来どおりメモ表へ記録する。
また、`cfgCount` が有効なときの統計カウンタは、`PegRt.nomemo` が `evalBody#` を経由して `statsEvaluations` を記録する既存の経路をそのまま用いる。

### 2. `ChunkTable` のスライディングウィンドウ回収

`Peg.Runtime.Internal` の `Ctx` に現在アクティブなバックトラック起点の下限オフセット（`choice`、先読み述語 `andP` と `notP`、繰り返し、および左再帰の開始位置のうち最古の未確定位置）を追跡する状態を導入する。
解析の進行に伴い確定済みとなったオフセット境界より前の領域について、`ChunkTable` 上の該当チャンクを解放（ビットマップのクリアおよび `emptyCh` への差し替え）し、古い `Entry` と `SmallMutableArray` を GC で回収可能にする。

チャンク解放は未確定のバックトラック起点より手前の位置に限って実行するため、バックトラック時に必要なメモ表エントリが失われることはない。
また、回収境界をまたいでチャンク配列の添字をオフセットから算出する際は、既存のチャンクサイズ（32 要素）または縮小後のチャンクサイズに対してビットマスク演算の整合を保つ。

### 3. `Syntax.hs` の `build.go` における構文木構築の割り当て削減

`packages/peg-runtime/src/Peg/Runtime/Syntax.hs:372-391` の `build` における `go` の再帰的リスト構築と `gap` トークン生成を見直し、中間リストのコンスセル割り当てとスタック消費を削減する。
具体的には、`go` を末尾再帰の逆順蓄積および単一走査の構築（または子要素配列の直接構築）へ改め、パーサ側の `Child` 蓄積における不要な連結割り当てをあわせて減らす。
この変更は内部表現の構築手順にとどめ、`GreenNode`、`GreenToken`、および `SyntaxNode` の公開インタフェースは変更しない。

## 実装しないこと

外部公開 API（`parse`、`parseSyntax`、`parseSyntaxRecover`、`runParser`、および `Peg.Runtime.Syntax` の公開アクセサ群）の型シグネチャは変更しない。
制限付き左再帰の成長規則（[ADR 0024](0024-discard-seed-dependents-only.md)）および構文エラー回復の意味論（[ADR 0021](0021-error-recovery.md)）は変更しない。
CBOR 直接出力側のボトルネック解消は [ADR 0150](0150-optimize-direct-cbor-encoding.md) で扱い、本 ADR には含めない。

## 型とデータ構造

`Peg.Grammar.Check` の `Memoisation` 型自体は維持し、`ruleMemoisation` の判定条件に葉規則判定述語を追加する。
`Peg.Runtime.Internal` では、チャンク解放境界を保持する最小の状態を `Ctx` および `ChunkTable` に持たせる。

```haskell
-- Peg.Grammar.Check
isLeafRule :: Grammar -> Analysis -> Rule -> Bool

-- Peg.Runtime.Internal
-- Ctx 内のアクティブなバックトラック起点スタックまたは最小オフセット
-- ChunkTable の確定済みチャンクを解放する操作
pruneChunksBefore :: ChunkTable s v -> Int -> ST s ()
```

`GreenNode`（`Syntax.hs:126-130`）の公開アクセサ `greenNodeKind` と `greenNodeChildren` の型は維持し、`build` 内部の作業領域のみを最適化する。

## 不変条件

- `I1`: 任意の文法（自動無メモ化対象の葉規則、左再帰規則、引数付き規則、順序付き選択、エラー回復、および `%nomemo` を含む）と任意の入力について、本変更後のパーサが返す `AST`、`SyntaxNode`、`ParseError`、および `SyntaxError` 一覧は、変更前の実装と完全に一致する。
- `I2`: 同一の文法と入力について、`Peg.Grammar.Interpret` と `Peg.Codegen` の生成パーサは `ruleMemoisation` の分類および `cfgCount` 下の `Stats`（評価回数とメモ登録数）で一致する。
- `I3`: メモ化が有効（`cfgMemo = True`）かつ非左再帰の文法において、自動無メモ化の対象外となる非葉規則は各 `(規則, オフセット)` で高々 1 回しか評価されず、スライディングウィンドウ回収によって未確定バックトラック先のエントリが削除されない。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空入力および 1 文字入力 | 結果、位置、およびエラー期待集合が変更前と一致する | I1, I2 |
| チャンク境界（32 B、33 B、64 B）をまたぐオフセットでバックトラックする入力 | 解放されずに残ったエントリが参照され、結果が変更前と一致する | I1, I3 |
| 自動無メモ化される葉規則と通常の非葉規則が混在する入力 | インタプリタと生成コードの `Stats` および構文木が一致する | I1, I2 |
| 最悪ケースのバックトラックを誘発する選択と深い入れ子を含む入力 | 非葉規則の評価回数が入力長に対して線形にとどまる | I3 |
| エラー回復および左再帰成長ループが発生する入力 | 回復ノードとエラー一覧が変更前と一致する | I1 |

## 受けいれ条件

- `A1`: `peg-runtime`、`peg-grammar`、`peg-codegen`、`peg-cli`、`peg-lsp` の全テストスイート、および `verification/check.sh` が通る。
- `A2`: 同一環境（`peg-hs-bench`、`+RTS -T -A64m`）で、`json large / parse` の最大常駐量が現行値 418,099,072 B から 50% 以上削減（209 MiB 以下）され、経過時間中央値が現行値 1,568.012 ms から 40% 以上短縮（940 ms 以下）される。
- `A3`: 同一環境（`peg-hs-bench`、`+RTS -T -A64m`）で、`peg large / parse` の最大常駐量が現行値 215,231,416 B から 40% 以上削減（129 MiB 以下）され、経過時間中央値が現行値 1,129.620 ms から 35% 以上短縮（735 ms 以下）される。

## テスト設計

実装前に以下のテストを追加し、各変更の前後で検証する。

- `ADR 0149 I1: auto-nomemo and sliding chunk table preserve parse, recovery, and green tree`: `peg-runtime` および `peg-codegen` のテストスイートに、空入力、チャンク境界オフセット、葉規則、左再帰、およびエラー回復を含む入力で変更前後の `AST`、`SyntaxNode`、`SyntaxError` が一致することを確かめるテストを追加する。
- `ADR 0149 I2: interpreter and codegen agree on ruleMemoisation and stats`: `peg-codegen` のテストに、葉規則を含む文法でインタプリタと生成パーサの `ruleMemoisation` 結果および `Stats` カウントが一致することを確かめるテストを追加する。
- `ADR 0149 I3: sliding window retains active backtrack entries and keeps linear evaluations`: `peg-runtime` のテストに、長い先読みバックトラックを伴う文法で非葉規則の `statsEvaluations` が入力長に対して線形であることを確かめるテストを追加する。

## トレードオフ

葉規則を自動無メモ化すると、親規則のバックトラックによって同じ位置から葉規則が複数回呼ばれる場合に再評価が起きる。
しかし、文字クラスやリテラルのみの葉規則は 1 回の評価コストが `ChunkTable` のビットマップ参照およびチャンク確保コストより小さいため、全体の時間とメモリ常駐量の双方で利益が上回る。

スライディングウィンドウ回収は、チャンク単位の解放境界の判定と管理の複雑さをランタイムに追加する。
一方で、入力全体にわたって全チャンクを保持し続ける現状に比べ、大規模入力での `Gen 1` 常駐量と STW GC 時間を根本的に削減できる。

## 参考文献

- [1] K. Mizushima, A. Maeda, and Y. Yamaguchi, "Packrat parsers can handle practical grammars in mostly constant space," in Proc. PASTE 2010, pp. 29-36, 2010.
- [2] K. Kuramitsu, "Elastic sliding window for linear-time packrat parsing," in Proc. SLE 2015, pp. 137-148, 2015.
- [3] R. R. Redziejowski, "Parsing expression grammar as a primitive recursive-descent parser with backtracking," Fundamenta Informaticae, vol. 79, no. 3-4, pp. 513-524, 2007.
- [4] [2026-12-18 ボトルネック調査記録](../benchmarks/2026-12-18-post-adr0145-bottleneck.md)、2026-12-18 参照。
