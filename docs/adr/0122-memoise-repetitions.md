# ADR 0122: 繰り返しを位置ごとにメモ化する

Status: superseded [{"part":"実装しないこと（繰り返しのメモ化を外す記法）と不変条件の対象文法","by":["docs/adr/0129-selectively-disable-repetition-memoisation.md"],"kind":"replace"}]

## 文脈

[ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md) の毎晩の fuzzing を手で一度動かしたところ、[ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md) I2 が失敗した (GitHub Actions のラン 48278838249)。
インタープリターの `interpretValueRecover` が、1 ケースのアロケーションの上限の 4,000,000,000 バイトを超えた。
文法は `%module M` の行と `S<-(!(((!()))).!((S^l)))*((('c')))` の行からなり、入力は `c` を主とする 2311 文字だった。

原因は、`*` と `+` の繰り返しがメモ化されないことにある。
メモ化は規則の呼び出しにだけ効き ([ADR 0006](0006-memoization-control.md))、繰り返しは毎回、最初の位置から終わりまで回る。
規則が入力の各位置から呼ばれ、その規則の中の繰り返しが入力の終わりまで回ると、規則の本体の評価は位置ごとに一回でも、繰り返しの反復は位置の数の二乗だけ回る。
繰り返しの中の先読みに、さらに終わりまで回る繰り返しを入れると、三乗になる。

この増え方は、[ADR 0007](0007-performance-discipline.md) の保証を破らない。
[ADR 0007](0007-performance-discipline.md) は、保証を「規則本体の評価回数は位置×規則あたり高々一回」とし、壁時計の時間を保証しないと書いている。
しかし、利用者が任意の文法を書けるインタープリター ([ADR 0090](0090-grammar-interpreter-without-ghc.md)) と、それを包む C のライブラリ ([ADR 0113](0113-c-library-of-the-grammar-interpreter.md)) では、数 KB の入力で数 GB を使う文法を書けることになる。

パックラット構文解析の元の定式化 (Ford 2002) は、繰り返しを右再帰の規則に書き換え、ほかの規則と同じくメモ化する。
`A*` は、新しい規則 `R <- A R / ''` と同じである。
peg-hs は繰り返しを規則にせず、ループのコンビネーターで評価するので、この書き換えで得られる線形の評価回数を持たない。

## 調査した事項

計測には、main の a0a3204 と同じインタープリターの `peg-hs` を使った。
バイナリは 712b5c8 ([ADR 0113](0113-c-library-of-the-grammar-interpreter.md)) の後に作ったもので、`git log -- packages/peg-runtime/src/Peg/Runtime/Internal.hs packages/peg-grammar/src/Peg/Grammar/Interpret.hs` の最後のコミットは 712b5c8 である。

### 繰り返しの評価の仕方

- `many` と `skipMany` は、反復を位置 `j` から次の位置へ進めるループで、メモ表を引かない (`packages/peg-runtime/src/Peg/Runtime/Internal.hs:638`、`:653`)。反復がラベルを投げると、繰り返し全体がそのラベルを投げる (`:644`、`:659`)。`many1` と `skipMany1` は、一回の反復の後に `many` と `skipMany` を続ける (`:649`、`:664`)。
- インタープリターは、`OStar` を `manyS` に、`OPlus` を `many1S` に渡す (`packages/peg-grammar/src/Peg/Grammar/Interpret.hs:570-571`)。`manyS` と `many1S` は `many` と `many1` を包む (`Internal.hs:984`、`:988`)。
- 生成器も、`EStar` と `EPlus` を `PegRt.many`、`PegRt.skipMany`、`PegRt.manyS` などに書き出す (`packages/peg-codegen/src/Peg/Codegen.hs:1040-1041`、`:1288-1289`)。
- 規則のメモ化は `memo`、`memoArg`、`memoLR` が受け持ち、`%nomemo` の規則は `nomemo` で毎回評価する (`Internal.hs:844`、`:862`、`:896`、`:882`)。`memo`、`memoArg`、`nomemo` は `evalBody` で本体を評価する (`Internal.hs:776`)。`memoLR` は成長の反復ごとに本体を評価する (`Internal.hs:917-922`)。どの項目も、結果、失敗の記録、回復の構文エラー、左再帰の種への依存を持つ。
- `evalBody` は、`cfgCount` が真のとき、名前と位置ごとに評価の回数を `statsEvaluations` に数える (`Internal.hs:757` の `countEval`)。鍵に規則の引数は入らない。規則の名前は、この数と、`conformance/bench-main` の `--memo-report` の表にだけ使われる。
- `cfgMemo` が偽のとき、左再帰に関与しない規則はメモ化されない。左再帰の規則は常にメモ化される (`Internal.hs:279-281`)。
- インタープリターでは、述語の読まない引数をメモ表の鍵に入れない (`Interpret.hs:636-639`)。
- 回復のあるインタープリターの関数 `interpretRecover` と `interpretValueRecover` は、`defaultConfig` を使い、設定を受け取らない (`Interpret.hs:607-611`、`:620-625`)。設定を受け取るのは回復のない `interpretWith` である (`Interpret.hs:641`)。
- 群の中の述語と引数は、群より左の束縛を参照できる ([ADR 0083](0083-bindings-inside-a-group-are-not-visible.md))。

### 増え方の計測

文法 `S <- (. !S)* 'c'` (以下、繰り返しの文法) と、同じ言語を繰り返しの代わりに右再帰の規則で書いた文法 `S <- R 'c'` / `R <- . !S R / ''` (以下、右再帰の文法) に、`c` を `n` 個並べた入力を与えた。
`peg-hs parse --interpret --format json G F +RTS -s` の `bytes allocated` は次のとおりだった。

| n | 繰り返しの文法 | 右再帰の文法 |
| --- | --- | --- |
| 400 | 47,993,896 | 1,514,784 |
| 800 | 188,967,752 | 2,644,416 |
| 1600 | 751,038,408 | 4,937,008 |

繰り返しの文法は `n` が倍になると約 4 倍になり、右再帰の文法は約 2 倍になる。
右再帰の文法では、先読みの中の `S` の呼び出しも、規則 `R` の呼び出しもメモ化され、線形に戻る。

調べものを任せたエージェントは、ほかに次を報告した。
入力は `printf 'c%.0s' $(seq 1 $n) > f` で作り、インタープリターは同じ `peg-hs parse --interpret --format json` に `+RTS -s` を付けて測った。

- ラン 48278838249 の文法と入力では、アロケーションは約 6,992,700,000 バイトだった。`c` が 3200 個の入力では約 13,400,000,000 バイトだった。
- `peg-hs gen` の出力を `ghc-9.10.3 -O1` でビルドしたパーサーで、ラン 48278838249 の文法の `parse` と `parseRecover` を測ると、`c` が 1600 個で約 700,900,000 バイト、3200 個で約 2,794,500,000 バイトだった。
- 繰り返しの本体が規則を呼ばなくても起きる。`S <- (. !T)* 'c'` と `T <- (.)* 'c'` では、`c` が 800 個で約 160,500,000 バイトで、倍ごとに約 4 倍になった。
- `S <- (. &(.*) !S)* 'c'` は、`c` が 100、200、400 個で約 21,000,000、137,000,000、972,000,000 バイトだった。

## 実装すること

### 繰り返しの残り

繰り返しを、Ford の書き換えと同じ評価回数で評価する。
`*` の繰り返しの、位置 `j` から後ろの部分 (以下、繰り返しの残り) をメモ化の単位とする。
繰り返しの残りは、次のとおりに決まる。

- 位置 `j` で反復が位置 `k` まで進めば、その反復の結果と、位置 `k` からの繰り返しの残りをつないだもの。
- 反復がラベルを投げれば、そのラベルを投げる。
- そのほか (反復が失敗するか、進まない) は、位置 `j` での空の一致。

`A+` は、位置 `j` からの `A*` の繰り返しの残りを引き、それが空の一致なら失敗とする。
`A` は空の入力に一致しない (`repetitionErrors`、`packages/peg-grammar/src/Peg/Grammar/Check.hs:180`) ので、これは一回の `A` の後に `A*` を続けたものと同じ結果になる。

### 鍵と中身

- **鍵**: 繰り返しの残りの項目は、繰り返しの場所と位置で引き、規則に引数があれば引数の値も鍵に入れる。インタープリターでは、規則の鍵と同じく、述語の読む引数だけを入れる。
- **場所の番号**: 繰り返しの場所は、規則と、その規則の本文の式の木を前順 (外側が先) にたどって `*` と `+` を数えた 1 始まりの番号で決める。番号は peg-grammar の一つの関数で付け、インタープリターと生成器が共有する。
- **中身**: 規則の項目と同じく、結果、失敗の記録、回復の構文エラー、左再帰の種への依存を持つ。評価には `evalBody` を使う。左再帰の成長ループは、種に依存した繰り返しの残りの項目を、規則の項目と同じく捨てる ([ADR 0024](0024-discard-seed-dependents-only.md))。

### メモ化する繰り返し

次の両方を満たす繰り返しをメモ化する。

- 繰り返しを含む規則が、`memo`、`memoArg`、`memoLR` でメモ化される。`%nomemo` の規則 ([ADR 0017](0017-nomemo-implementation.md)) の中の繰り返しは、メモ化しない。利用者が、その規則のメモリを減らすことを選んだためである。
- 繰り返しの本体が、繰り返しより外で束縛された名前を、述語でも引数でも参照しない。参照すると、同じ場所と位置でも束縛の値によって結果が変わり、鍵で区別できないためである。

メモ化しない繰り返しは、今の `many` と同じループで評価する。

### 切り替えと数え方

- **切り替え**: `cfgMemo` を偽にすると、左再帰の規則の中のものも含めて、繰り返しのメモ化を切る。
- **反復の数え方**: 繰り返しの反復を一回試みるたびに、`cfgCount` が真なら、`statsEvaluations` に、繰り返しの名前と、反復を試みた位置で数える。メモ化する繰り返しでもしない繰り返しでも、`cfgMemo` の値によらず数える。
- **項目の数え方**: 繰り返しの残りの項目は、`bumpEntries` で、繰り返しの名前で数える。
- **名前**: 繰り返しの名前は `<規則の名前>*<場所の番号>` とする。`*` は規則の名前に使えないので、規則の名前と重ならない。`conformance/bench-main` の `--memo-report` は `statsEntriesByRule` の鍵をすべて出すので、変えずにこの名前の行も出す。

### 二つの評価器

インタープリター (`Peg.Grammar.Interpret`) と生成器 (`Peg.Codegen`) の両方を変える。
両者は同じ `peg-runtime` のコンビネーターを使い、[ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md) の [ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md) I3 と `Agreement` のテストが、両者の結果の一致を確かめているためである。

- `peg-runtime` に、繰り返しの残りをメモ化するコンビネーターを足す。値を集める形 (`many`、`many1`、`manyS`、`many1S` に当たるもの) と、捨てる形 (`skipMany`、`skipMany1` に当たるもの) を持つ。今の `many` と `skipMany` にも、反復を数えるために繰り返しの名前を渡す。
- インタープリターは、規則ごとのメモ表 (`Store`) に、繰り返しの場所ごとの表を足す。
- インタープリターに、設定を受け取る `interpretRecoverWith` と `interpretValueRecoverWith` を足す。テストで `cfgMemo` と `cfgCount` を変えるためである。
- 生成器は、メモ化する繰り返しごとに表を確保し、新しいコンビネーターを書き出す。生成したモジュールの公開の API は変えない。
- 生成物が変わるので、`CABAL=cabal-3.16.1.0 scripts/regen-fixtures.sh` で生成物を作り直す。

### 回帰のケースと仕様書

- ラン 48278838249 の文法と入力を、`packages/peg-codegen/test/fuzz/regressions/adr0122_repetition_in_negative_lookahead.grammar` と `.input` に置く ([ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md) の回帰のケースの形)。
- 仕様書の英語版 (`docs/specifications.md`) で、メモ化を説明する段落 (拡張の節の "Because of this invariant" で始まる段落) の後に、繰り返しの残りも位置ごとに一回だけ評価する段落を足し、この ADR へのリンクを添える。日本語版 (`docs/specifications.ja.md`) の対応する段落 (「この不変条件があるので」で始まる段落) の後にも、同じ段落を足す。

## 実装しないこと

- **`?` のメモ化**: `?` はループを持たず、一回の評価が一回の試行で終わるので、メモ化しない。
- **先読みの結果のメモ化**: `&` と `!` の中の式は、規則と繰り返しのメモ化を通して位置ごとに一回に抑えられる。先読みそのものの項目は作らない。
- **外の束縛を参照する繰り返し**: 束縛の値を鍵に入れてメモ化することはしない。生成したパーサーでは束縛の値が任意の Haskell の型を持ち、鍵にできないためである。この繰り返しは二乗で増えうる。
- **評価の歩数の上限**: インタープリターに、評価の歩数の上限を足して打ち切ることはしない。必要なら別の ADR で決める。
- **繰り返しのメモ化を外す記法**: 繰り返しだけのメモ化を外す記法は作らない。外したいときは、規則ごと `%nomemo` にする。
- **メモ表の大きさの上限**: 上限と破棄は持たない ([ADR 0006](0006-memoization-control.md) の「実装しないこと」)。
- **左再帰の二乗の上界**: [ADR 0007](0007-performance-discipline.md) の、左再帰の成長ループの最悪二乗は変えない。
- **アロケーションや時間のテスト**: 性能の計測値をテストの合否にしない ([ADR 0007](0007-performance-discipline.md) のテスト設計)。線形性は、評価の回数の性質 (I2) で確かめる。

## 不変条件

ここで「対象の文法」は、読み込める文法のうち、左再帰に関与する規則、`%nomemo`、引数のある規則、外の束縛を参照する繰り返しのどれも持たないものを指す。
「評価器」は、インタープリターの `interpretWith`、`interpretRecoverWith`、`interpretValueRecoverWith` と、生成したパーサーの設定を受け取る入口 (`peg'parseWith` など、`--debug-entry` で生成したもの) を指す。

- **I1**: 任意の文法と入力について、どの評価器でも、`cfgMemo` を真にした結果 (構文木、値、構文エラー、失敗の報告) は、偽にした結果と等しい。
- **I2**: 対象の文法と任意の入力について、`cfgMemo` と `cfgCount` を真にして評価すると、`statsEvaluations` のどの鍵 (規則の名前か繰り返しの名前と、位置) の値も 1 以下である。
- **I3**: `%nomemo` の規則の中の繰り返しについて、`statsEntriesByRule` に、その繰り返しの名前の項目は無い。

I2 から、長さ `n` の入力での `statsEvaluations` の値の合計は、規則の数と繰り返しの場所の数の和に `n + 1` を掛けた数以下になる。
この ADR の前の実装でも、反復を数えるようにすれば、繰り返しの文法で I2 は偽になる。

境界の入力は次のとおりである。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 繰り返しの文法と空の入力 | メモ化の有無で結果が等しく、各鍵の評価は 1 回以下 | I1, I2 |
| 繰り返しの文法と `c` が一つの入力 | 同上 | I1, I2 |
| 繰り返しの文法と `c` が 1600 個の入力 | 各鍵の評価は 1 回以下で、合計は (1 + 1) × 1601 以下 | I2 |
| `S <- (. &(.*) !S)* 'c'` と `c` が 400 個の入力 | 鍵 `S*1` と `S*2` (`.*`) の各位置の評価は 1 回以下で、合計は (1 + 2) × 401 以下 | I2 |
| `S <- 'a'+ 'c'` と、空の入力、`c` だけの入力、`aac` | メモ化の有無で結果が等しく、各鍵の評価は 1 回以下 | I1, I2 |
| 入れ子の繰り返し `S <- ('a' 'b'*)* 'c'` と `abbabc` | 同上で、鍵は `S*1` (外側) と `S*2` (内側) | I1, I2 |
| 繰り返しを持たない文法 | メモ化の有無で結果が等しく、`statsEvaluations` の鍵は規則の名前だけ | I1, I2 |
| 回復のない評価器で、繰り返しの中で回復しないラベルを投げる文法 | メモ化の有無で、同じラベルの失敗になる | I1 |
| 回復のある評価器で、繰り返しの中に回復するラベルがある文法 | メモ化の有無で構文エラーが等しい | I1 |
| 引数のある規則の中の繰り返し | メモ化の有無で結果が等しい | I1 |
| 外の束縛を述語で参照する繰り返し `S <- x:N (&{ x > 0 } .)*` を二つの位置から呼ぶ文法 | メモ化の有無で結果が等しい | I1 |
| 左再帰の規則の中の繰り返し | メモ化の有無で結果が等しい | I1 |
| `%nomemo` の規則の中の繰り返し | 繰り返しの項目は作られない | I1, I3 |

## 受けいれ条件

- **A1**: 回帰のケース `adr0122_repetition_in_negative_lookahead` が、[ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md) の `fuzz` の回帰のケースとして、[ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md) I1 と [ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md) I2 の上限の中で通る。
- **A2**: 毎晩の fuzzing (`nightly-fuzz.yml`) を手で一度動かし、[ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md) I2 が 100,000 ケースを通る。[ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md) A3 の [ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md) I2 の分も、このときに確かめる。
- **A3**: 予算の一覧 (`docs/budgets.md`) の言語サーバーの二つの予算を、CI の計測で満たす。
- **A4**: JSON の文法で、`--memo-report` の文書 (約 7 万 7 千文字) のメモ表の項目の数と、80 万文字の文書 (`--memory memoised 10000`) の最大の常駐メモリを、この ADR の前と後で測り、`docs/benchmarks/` にスナップショットとして置く ([ADR 0017](0017-nomemo-implementation.md) と同じ測り方)。値に上限は置かない。

## テスト設計

テストを先に書き、反復の数え方だけを入れた段階で、I2 のテストが繰り返しの文法で落ちることを確かめてから、メモ化を実装する。

- **T1** (I1): `ADR 0122 I1: memoising repetitions does not change the result` を、`packages/peg-codegen/test` の性質のテストとして書く。
  [ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md) の文法の生成器と、長さ 64 以下の入力を使い、インタープリターの三つの評価器を `cfgMemo` の真と偽で比べる。
  `cfgMemo` が偽だと規則のメモ化も切れて指数の時間になりうるので、[ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md) と同じ 5 秒とアロケーションの上限をかけ、偽の側が上限を超えたケースは捨てる (`discard`)。
  生成したパーサーは、`--debug-entry` で生成したフィクスチャーの文法 (`Fixture.Differential` と、境界の表の文法を足したもの) について、同じく比べる。
- **T2** (I2): `ADR 0122 I2: each rule and repetition suffix is evaluated at most once per position` を書く。
  境界の表の対象の文法を、`cfgCount` を真にしてインタープリターで評価し、`statsEvaluations` のどの値も 1 以下であることと、繰り返しの名前の鍵 (`S*1` など) があることを確かめる。
  生成したパーサーは、境界の表の文法を `CABAL=cabal-3.16.1.0 scripts/regen-fixtures.sh` で `--debug-entry` を付けて生成し、同じく確かめる。
- **T3** (I3): `ADR 0122 I3: repetitions in %nomemo rules are not memoised` を書き、`statsEntriesByRule` を確かめる。
- **T4** (A1): `ADR 0122 A1: the regression of a repetition in a negative lookahead passes` を書き、回帰のケースを [ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md) の回帰のケースと同じ上限で確かめる。`ADR 0121 A1: the regressions pass` も、同じケースを確かめる。
- **T5** (A2): 実装のプルリクエストがマージされた後に、`nightly-fuzz.yml` を `workflow_dispatch` で動かし、ランの番号と結果をプルリクエストに書く。手で確かめる。
- **T6** (A3): 既存の予算の確かめ ([ADR 0102](0102-judge-performance-budgets-in-ci.md)) が CI で通ることを見る。
- **T7** (A4): `conformance/bench-main` の `--memo-report` と `--memory memoised 10000` で、前と後を測る。手で確かめる。

既存のテスト (`Agreement`、適合性のテスト、[ADR 0017](0017-nomemo-implementation.md) の `%nomemo` のテスト、生成物の比較、`conformance/test/ComplexityMain.hs` の評価の回数の比較) は、そのまま通る。

## トレードオフ

- **メモリ**: 繰り返しの残りの項目が、繰り返しの反復ごとに一つ増える。字句の規則の `[a-z]*` のような繰り返しも、メモ化する規則の中にあれば項目を作る。増え方は A4 で測る。増えた分は、規則ごとの `%nomemo` で減らせるが、その規則の中の繰り返しの線形性も失う。
- **再帰の深さ**: 今の `many` は末尾の再帰のループだが、繰り返しの残りは、反復の結果と次の残りをつなぐので、反復の数だけ深い再帰になる。長い繰り返しでは、スタックの使用量が反復の数に比例する。この分も A4 の最大の常駐メモリに含めて測る。
- **時間の定数倍**: 繰り返しの反復ごとに、表を引き、項目を書く。二乗にならないふつうの文法では、この分だけ遅くなりうる。言語サーバーの予算 (A3) で、遅くなりすぎないことを確かめる。
- **繰り返しだけの opt-out が無い**: 繰り返しのメモ化だけを外す記法を作らないので、規則のメモ化を残して繰り返しのメモ化を外すことはできない。記法を増やすより、評価回数の保証を一つの形に保つことを選んだ。
- **外の束縛を参照する繰り返し**: メモ化しないので、二乗の増え方が残る。
- **歩数の上限を足さない**: メモ化で線形に戻せる文法では、上限が無くても止まる。左再帰の二乗など、残る増え方への備えは、必要になったときに別の ADR で決める。

## 参考文献

- Bryan Ford, "Packrat Parsing: Simple, Powerful, Lazy, Linear Time", ICFP 2002. 繰り返しを右再帰の規則に書き換えてメモ化する定式化。
- [ADR 0006](0006-memoization-control.md)、[ADR 0007](0007-performance-discipline.md)、[ADR 0017](0017-nomemo-implementation.md)、[ADR 0024](0024-discard-seed-dependents-only.md)、[ADR 0083](0083-bindings-inside-a-group-are-not-visible.md)、[ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md)
