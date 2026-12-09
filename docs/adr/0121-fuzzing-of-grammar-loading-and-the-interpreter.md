# ADR 0121: 文法の読み込みとインタープリターの fuzzing

Status: accepted-pending

## 文脈

peg-hs は、利用者が書いた文法のテキストと、その文法で読む入力の二つを外から受け取る。
CLI の `peg-hs parse --interpret`、wasm、C のライブラリ (libpeghs) は、どれも同じ段を通って文法を読み、インタープリターを組み立てて入力を読む。
この段が、ある文法やある入力で例外を出したり、終わらなかったりすると、プレイグラウンドの worker や、libpeghs を組み込んだプログラムが止まる。

これまでのテストは、固定の入力か、小さな生成器の入力でこの段を確かめてきた。
しかし、セキュリティの監査は、二度とも継続的な fuzzing を範囲の外に置いた。
2026-11-07 の監査は、入れ子の深い文法と JSON が小さな入力で超線形の時間とメモリを使うこと (SEC-06) を見つけた。
この欠陥は、狙って作った入力で見つかったもので、入力の形しだいで時間とメモリが跳ねる欠陥がこの段にありうることを示している。

そこで、文法の読み込みとインタープリターの parse の二つを対象に、生成した大量の入力を流す fuzzing を入れる。
PR では、固定のシードで短く流し、変更が持ち込んだ欠陥を止める。
毎日の定期の実行では、毎回違うシードで長く流し、まだ見つかっていない欠陥を探す。
対象と頻度は、メンテナーが決めた。

## 調査した事項

origin/main (3be5544) を読んで確かめた。

### 外からの入力が入る箇所

- 文法のテキストは `Peg.Grammar.Parser.parseGrammar :: Text -> Either [Diagnostic] Grammar` (`packages/peg-grammar/src/Peg/Grammar/Parser.hs:36`) が読む。
- `%module` の行が無い文法は、この段で誤りになる (`packages/peg-grammar/src/Peg/Grammar/Assemble.hs:232` の `"missing %module directive"`)。
- 文法のテキストからインタープリターまでの純粋な段は、peg-lsp パッケージのモジュール `Peg.Lsp.Interpret` の `interpreted :: Predicates -> [(FilePath, Text)] -> Text -> Maybe Text -> Either [Value] ([Value], Interpreter)` (`packages/peg-lsp/src/Peg/Lsp/Interpret.hs:56`) にある。
  `parseGrammar`、`resolveImports`、`expandTemplates`、`check`、`interpreter` (または `interpreterIgnoringPredicates`) の順に通す。
  このモジュールは wasm と libpeghs が使う (同 :1-2)。
  wasm の `parseInputJson` (`wasm/src/Peg/Wasm.hs`) と libpeghs の `peghs_grammar_load` (`packages/peg-clib/src/Peg/CLib.hs:58`) が `interpreted` を呼ぶ。
- 言語サーバーは `interpreted` を使わず、`parseFragments` と `parseTops` を import して文法を読む (`packages/peg-lsp/src/Peg/Lsp/Server.hs:83`、:89 の import)。
- `Predicates` の値は二つある。
  wasm は、要求に指定が無ければ `RejectPredicates` を使う。
  libpeghs は、常に `IgnorePredicates` を使う (`packages/peg-clib/src/Peg/CLib.hs:58`)。
  CLI は、`--ignore-predicates` が無ければ `interpreter` を、あれば `interpreterIgnoringPredicates` を使う (`packages/peg-cli/app/Command/Parse.hs:204` の `interpretFile`)。
- インタープリターの入口は `packages/peg-grammar/src/Peg/Grammar/Interpret.hs` にある。
  - `interpreter :: Grammar -> Analysis -> Either [Diagnostic] Interpreter` (:195)
  - `interpreterIgnoringPredicates :: Grammar -> Analysis -> ([Diagnostic], Either [Diagnostic] Interpreter)` (:329)
  - `interpret :: Interpreter -> Maybe Text -> Text -> Either ParseError SyntaxNode` (:602)
  - `interpretValueRecover :: Interpreter -> Maybe Text -> Text -> (SyntaxNode, [SyntaxError], Maybe Json)` (:620)
- libpeghs の `peghs_parse` は、`interpretValueRecover` の結果を `Peg.Runtime.Json.parseResultJson` で JSON の値にし、`Peg.Runtime.Json.renderJson` でテキストにする (`packages/peg-clib/src/Peg/CLib.hs:73-77`)。
  例外は `try` で受けて、戻り値 -2 にする (同 :96, :116)。

### 資源の上限

- 文法の式の入れ子の深さには上限 256 がある (`packages/peg-grammar/src/Peg/Grammar/SelfHostedSyntax.hs:299-300` の `maxDepth = 256`)。
  深さの数え方は [ADR 0080](0080-fixes-of-the-security-audit-of-2026-11-07.md) が決めた。
  群の括弧、前置と後置の演算子、ラベル、テンプレートの呼び出しの引数が、それぞれ一段と数える。
  256 段の文法は通り、257 段の文法は `the expression nests deeper than 256` の誤りになる。
- 2026-11-06 の監査は、テンプレートの展開の深さの上限を 64、引数の大きさの上限を 10000 と記録した (`docs/audits/2026-11-06-security-audit.md:80`)。
- インタープリターと runtime には、再帰の深さ、メモ化の表の大きさ、入力の大きさ、時間の上限が無い。
  `git grep -n -i -E 'limit|maxDepth|depth|timeout|stack'` を `packages/peg-grammar/src/Peg/Grammar/Interpret.hs` と `packages/peg-runtime/src` に当てた。
  当たった定義 (成長のループの数を数える `ctxDepth` など) は、どれも上限ではなかった。

### 過去の監査

- 2026-11-06 の監査は、継続的な fuzzing を検証の範囲の外とした (`docs/audits/2026-11-06-security-audit.md:103`)。
- 2026-11-07 の監査も、継続的な fuzzing を範囲の外とした (`docs/audits/2026-11-07-security-audit.md:175`)。
- 同じ監査は SEC-06 (中) を記録した (同 :18)。
  入れ子の深い文法と深い JSON が、小さな入力で超線形の時間とメモリを使う。
  入力は、入れ子の深さを狙って作ったもので、`peg-hs gen` は N=8000 (約 16 KB) で 6.0 秒かかり、常駐メモリは 517 MB に達した (同 :84-86)。
- SEC-06 は、2026-11-08 の再監査で解消と記録された (`docs/audits/2026-11-08-security-audit-recheck.md:13`)。

### 今あるテスト

- プロパティテストには tasty-quickcheck を使う ([ADR 0013](0013-roadmap-toolchain-memo.md) :53)。
- ランダムな文法のテキストを作る生成器が二つある。
  - `genGrammar :: Gen Text` (`packages/peg-grammar/test/Labels.hs:561`) は、1〜3 の規則を持ち、開始の規則から全規則に届く文法を作る。
  - `packages/peg-codegen/test/Differential.hs` は、SplitMix の固定のシード 90 から 50 の文法を作る ([ADR 0090](0090-grammar-interpreter-without-ghc.md))。
    50 の文法は、それぞれ開始の規則を一つの entry として持つ (同 :47-50)。
- インタープリターと生成したパーサーの比べ合わせは `packages/peg-codegen/test/Agreement.hs` にある。
  - 比べる関数 `agree` (:340) は、モジュールの外に公開していない (:8 は `agreementTests` だけを公開する)。
  - 入力は `differentialInputs` (`packages/peg-codegen/test/Differential.hs:54-55`) で、`a`、`b`、`c` からなる長さ 0〜4 の文字列すべて (121 個) である。
  - 終わらないおそれのあるケースは、10 秒の `timeout` と、スレッドごとのアロケーションの上限 4,000,000,000 バイト (`setAllocationCounter` と `enableAllocationLimit`) で止める (`packages/peg-codegen/test/Agreement.hs:331-336` の `bounded`)。
- 文法に近い乱文字列の生成器 `genText` (`packages/peg-grammar/test/Incremental.hs:201`) は、`"ab %{}\n\t\r/#<-"` の文字から文字列を作る。
- peg-codegen のテストスイートは `-threaded -rtsopts "-with-rtsopts=-N"` で並列に動く (`packages/peg-codegen/peg-codegen.cabal` の `test-suite peg-codegen-test`)。
- tasty-quickcheck 0.11.1 は、`--quickcheck-tests` と、整数を取る `--quickcheck-replay` を持つ。
  失敗のときは、再現のためのオプションを出力する。

### 種になるファイル

- リポジトリの文法は、`packages/*/test/fixtures/*.hpeg` と `conformance/**/*.hpeg` にある。
  `conformance` の下には、`json/Json.hpeg`、`lua/Lua.hpeg`、`toml/Toml.hpeg`、`commonmark/` の 4 つと、`bench/` の 13 の文法がある (`git ls-tree -r --name-only origin/main conformance`)。
- 4 KiB を超える文法がある。
  `git cat-file -s` で、`conformance/lua/Lua.hpeg` は 8315 バイト、`conformance/toml/Toml.hpeg` は 9296 バイト、`conformance/commonmark/Block.hpeg` は 15652 バイトだった。
- 入力のデータは `conformance/data/` の下にある。
  `JSONTestSuite` は 320 ファイル、`lua-5.5.1-tests` は 36 ファイル、`toml-test` は 898 ファイルである。
- `%import` を持つ文法は、上の種の中に無い (`git grep -l '^%import' origin/main -- 'conformance/*.hpeg' 'packages/*/test/fixtures/*.hpeg'` は何も返さない)。

### CI

- `ci.yml` は main への push と pull_request で動き、`changes` のジョブの出力 `code` で、コードの変更が無いときにビルドとテストを省く (`.github/workflows/ci.yml:38-42`)。
- `ci.yml` は、引数なしの `peg-hs fmt --check` と `peg-hs lint` で、リポジトリのすべての `.hpeg` を検査する (`.github/workflows/ci.yml:113`、:116)。
  そのため、`Differential.hs` の文法は、拡張子を `.txt` にして検査の外に置いている (`packages/peg-codegen/test/Main.hs` の `fixtureSource`)。
- 定期の実行を持つワークフローは `nightly-proofs.yml` だけである。
  `cron: '0 18 * * *'` (18:00 UTC、日本の 3 時) と `workflow_dispatch` で動く (`.github/workflows/nightly-proofs.yml:3`、:8-11)。
- 定期の実行が失敗すると issue を作り、次に通った実行が閉じる。
  この処理は、`notify` のジョブが `scripts/proofs-issue.mjs` で行う (同 :27-47)。
  そのテスト `scripts/proofs-issue.test.mjs` は、`changes` のジョブの「Test the issue scripts and the budgets」のステップで動く (`.github/workflows/ci.yml:69-70`)。

## 実装すること

### fuzzing のテストスイート

`packages/peg-codegen` に、テストスイート `fuzz` を足す。
peg-codegen に置くのは、I3 が生成したパーサーの fixture (`Fixture.Differential`) を使うからである。

`fuzz` の依存は次のとおりとする。

- リポジトリの中のパッケージ: peg-grammar、peg-runtime、peg-lsp (`interpreted` と `Peg.Lsp.Json.renderJson` を使う)。
  peg-lsp は peg-grammar と peg-runtime だけに依存するので、循環しない。
- Hackage のライブラリ: base、text、bytestring、directory、filepath、tasty、tasty-hunit、tasty-quickcheck。tasty-hunit は `AgreementCheck` の `Assertion` に要る。QuickCheck の関数は tasty-quickcheck が再び公開するものを使う。
  peg-codegen のテストがすでに使っているものに限り、新しいライブラリを足さない。

`Agreement.hs` の比べ方 (`agree` とその補助) は、新しいモジュール `AgreementCheck` に移し、`peg-codegen-test` と `fuzz` の両方から使う。
`fuzz` の `hs-source-dirs` は、`peg-codegen-test` と同じく `test` と `test/generated` とする。

### 一つのケースの確かめ方

不変条件ごとに一つの QuickCheck のプロパティを置く (I1〜I3)。
一つのケースは、次の手順で確かめる。

1. 生成器が、文法のテキスト (と入力) を作る。
2. 対象の関数の結果を評価する。
   - I1 では、`Left ds` なら `ds` を `Peg.Lsp.Json.renderJson` でテキストにし、その長さを `evaluate` で求める。
     `Right (ws, ip)` なら、`ws` を同じくテキストにして長さを求め、`ip` を WHNF まで評価する。
     `ip` の中身は、I2 で入力を読ませて評価する。
   - I2 では、`interpretValueRecover ip Nothing x` の結果 `(tree, errs, ast)` を `Peg.Runtime.Json.parseResultJson (interpreterKindName ip) tree errs ast` で JSON の値にし、`Peg.Runtime.Json.renderJson` でテキストにして長さを求める。
     libpeghs と同じ形なので、木の末端まで評価される。
   - I3 では、`AgreementCheck` の比べ方で比べる。
3. 2 を、`Agreement.hs` の `bounded` と同じ形で囲む。
   5 秒の `timeout` と、スレッドごとのアロケーションの上限 4,000,000,000 バイトをかける。
   時間かアロケーションの上限を超えたら、ケースは失敗する。
   上限はケースを動かすスレッドに例外として届くので、並列に動いていても、どのケースが超えたかが分かる。
4. 2 で例外が出たら、ケースは失敗する。

### 文法の生成器

文法のテキストは、次の三種の生成器を等しい割合で混ぜて作る。
どの文法も UTF-8 で 4096 バイト以下とする。
4096 バイトを超えたものは、文字の境目で先頭から 4096 バイト以下に切る。

- **乱文字列**: `genText` と同じく、文法の記法に現れる文字から作る。
  文字は、`a`〜`z`、`A`〜`Z`、数字、空白、改行、`<`、`-`、`/`、`*`、`+`、`?`、`&`、`!`、`(`、`)`、`'`、`"`、`[`、`]`、`{`、`}`、`%`、`#`、`:`、`@`、`^`、`~`、`.`、`=`、`$`、`,` である。
  半分のケースでは、先頭に `%module M` の行を置く。
- **変異**: リポジトリの文法を種にして、1〜3 回の変異を加える。
  種は、`packages/*/test/fixtures/*.hpeg` と `conformance/**/*.hpeg` である。
  変異は、範囲の削除、範囲の複製、別の種の範囲の差し込み、一文字の置き換えの四つから選ぶ。
- **構造**: 深さ `d` を 0〜300 から選び、`d` 段の入れ子を一本だけ持つ文法を作る。
  入れ子は、群の括弧と前置と後置の演算子を並べて作る。
  ただし、`*` と `+` は、空列にマッチしうる式 (`?`、`&`、`!`、`*` を外側に持つ式) の外側に置かない。
  置くと、深さによらず `check` の繰り返しの検査で誤りになる (`packages/peg-grammar/src/Peg/Grammar/Check.hs:426-439` の `repetitionErrors`)。
  入れ子のほかの部分は `genGrammar` と同じ形にし、`%module M` を置く。
  `d` が 256 以下なら検査を通り、257 以上なら深さの誤りになる。

### 入力の生成器

I2 の入力は、読み込めた文法ごとに、次の二種から作る。
どの入力も UTF-8 で 4096 バイト以下とし、超えたものは文法と同じく切る。

- **文法の文字**: 文法の文字列のリテラルと文字クラスに現れる文字に、サロゲートを除く任意の Unicode の文字を 1 割混ぜて作る。
- **変異**: 種の文法が次の表の文法のときは、表の入力のファイルを種にして、文法と同じ四つの変異を加える。

| 文法 | 入力の種 |
| --- | --- |
| `conformance/json/Json.hpeg` | `conformance/data/JSONTestSuite/` の下の `*.json` |
| `conformance/lua/Lua.hpeg` | `conformance/data/lua-5.5.1-tests/` の下の `*.lua` |
| `conformance/toml/Toml.hpeg` | `conformance/data/toml-test/` の下の `*.toml` |

I3 の入力は、`Fixture.Differential` の 50 の entry のそれぞれについて作る。
`a`、`b`、`c` に、サロゲートを除く任意の Unicode の文字を 1 割混ぜた、長さ 0〜64 の文字列とする。

### 回帰のテスト

fuzzing が見つけた失敗のケースは、`packages/peg-codegen/test/fuzz/regressions/` に置く。
一つのケースは、文法の `<name>.grammar` と、I2 のときの入力の `<name>.input` の組とする。
拡張子を `.hpeg` にしないのは、壊れた文法が CI の `peg-hs fmt --check` と `peg-hs lint` を落とすからである。
`<name>` は `adr<NNNN>_<内容>` とし、直した ADR の番号を入れる。
`fuzz` は、乱数のケースの前に、このディレクトリのケースをすべて I1 と I2 で確かめる。

見つけた欠陥は、この ADR では直さない。
欠陥ごとに直す ADR とプルリクエストを作り、そのプルリクエストで回帰のケースを足す。

### PR での実行

`ci.yml` に、ジョブ `fuzz` を足す。

- `changes` の出力 `code` が `true` のときだけ動く。
- ubuntu-latest で、`cabal test peg-codegen:fuzz` を、プロパティごとに 2,000 ケースと固定のシードで動かす。
  オプションは `--quickcheck-tests=2000 --quickcheck-replay=<固定の整数>` で、固定の整数は `ci.yml` に書く。
- ジョブの `timeout-minutes` は 30 とする。
- `ci` のジョブの `needs` に `fuzz` を足す。

シードを固定するので、生成器と種のファイルと QuickCheck の版が同じなら、同じ入力が流れる。
そのため、PR で落ちたときの原因は、その PR の変更か、流れる入力を変えた変更 (生成器、種のファイル、ライブラリの版) のどちらかに絞られる。

### 定期の実行

`.github/workflows/nightly-fuzz.yml` を足す。

- `schedule` の `cron: '0 19 * * *'` (19:00 UTC、日本の 4 時) と `workflow_dispatch` で、main の先端に対して動く。
  `nightly-proofs.yml` の 18:00 UTC と重ならないように、1 時間ずらした。
- プロパティごとに 100,000 ケースを、シードを固定せずに動かす。
  ジョブの `timeout-minutes` は 120 とする。
- 失敗したときは、次のものをジョブの要約に書き、ログを artifact に残す。
  - tasty-quickcheck が出す再現のオプション (`--quickcheck-replay=...`)
  - 縮めたケースの文法と入力
- 定期の実行が失敗すると issue を作り、次に通った実行が閉じる。
  処理は `nightly-proofs.yml` の `notify` と同じ形で、新しい `scripts/fuzz-issue.mjs` が行う。
  issue を書く権限 (`issues: write`) は、この `notify` のジョブにだけ与える。
- `scripts/fuzz-issue.mjs` のテスト `scripts/fuzz-issue.test.mjs` を足し、`ci.yml` の「Test the issue scripts and the budgets」のステップで動かす。

### 文書

- 仕様書の英語版の「Conformance tests」の後に「Fuzzing」の節を、日本語版の「適合性テスト」の後に「ファジング」の節を足す。
  対象、不変条件、生成器、PR と定期の実行の違い、回帰のケースの置き場所を書き、この ADR へのリンクを付ける。
- README は変えない。
  README は利用者のための文書で、fuzzing は利用者の使い方を変えないからである。

## 実装しないこと

- **libFuzzer や AFL++ などのカバレッジに導かれた fuzzing**: GHC が出すコードには、これらのツールのカバレッジの計装が入らない。
  libpeghs の C の関数に当てても、導きに使えるのは C の薄い層だけになる。
- **libpeghs の C API、言語サーバー、wasm、JSON と CBOR の出力の fuzzing**: メンテナーが対象から外した。
  言語サーバーが文法を読む `parseTops` の段は、`interpreted` を通らないので、I1 では確かめられない。
  なお、言語サーバーには、JSON の解析とフレームの分解が任意のバイト列で終わることを確かめるプロパティがある (`packages/peg-lsp/test/Main.hs:52`)。
  このプロパティは、文法の読み込みは通らない。
- **`%import` のライブラリの読み込み**: 種にライブラリを持つ文法が無く、ライブラリの組み合わせを作る生成器は、この ADR の範囲を超える。
  `%import` を含む文法は、ライブラリを渡さずに読み、`resolveImports` の誤りの段だけを確かめる。
- **生成したパーサーの fuzzing**: 生成したパーサーは、ケースごとに GHC でコンパイルしなければ動かない。
  I3 で、固定の 50 文法の生成したパーサーとインタープリターを比べることで代える。
- **SEC-06 と同じ大きさの入力**: 生成器は 4096 バイト以下で、SEC-06 の 16 KB の入力には届かない。
  大きな入力での時間とメモリは、監査とベンチマークで見る。
- **見つけた欠陥の修正**: 欠陥ごとに別の ADR で直す。
- **時間と大きさの上限をインタープリターに足すこと**: 上限を足すかは、見つけた欠陥を直す ADR で決める。
- **OSS-Fuzz などの外のサービス**: 外のサービスに登録しない。

## 不変条件

- **I1**: UTF-8 で 4096 バイト以下の任意の文法のテキスト `t` と、`Predicates` の二つの値のそれぞれ `p` について、`interpreted p [] t Nothing` は 5 秒以内、アロケーション 4,000,000,000 バイト以内に、例外なしで評価を終え、`Left ds` ならば `ds` は空でない。
- **I2**: I1 で `Right (_, ip)` を返した任意の文法と、UTF-8 で 4096 バイト以下の任意の入力 `x` について、`interpretValueRecover ip Nothing x` は 5 秒以内、アロケーション 4,000,000,000 バイト以内に、例外なしで評価を終える。
- **I3**: `Fixture.Differential` の 50 の entry のそれぞれと、長さ 64 以下の任意の入力について、インタープリターと生成したパーサーは、`AgreementCheck` の比べ方で同じ結果を返す。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空の文法のテキスト | `Left ds` で `ds` は空でない | I1 |
| `%module` の無い文法 (`S <- 'a'` だけ) | `Left ds` で `ds` は空でない | I1 |
| `%module M` と `S <- 'a'` の二行の文法 | `Right` | I1 |
| 入れ子が 256 段の文法 | `Right` | I1 |
| 入れ子が 257 段の文法 | `the expression nests deeper than 256` を含む `Left` | I1 |
| `%import` を含み、ライブラリを渡さない文法 | `Left ds` で `ds` は空でない | I1 |
| 読み込めた文法と空の入力 | 例外なしで終わる | I2 |
| 読み込めた文法と、UTF-8 でちょうど 4096 バイトの入力 | 上限の中で例外なしで終わる | I2 |
| 読み込めた文法と、サロゲートを除く任意の Unicode の文字からなる入力 | 例外なしで終わる | I2 |
| `Fixture.Differential` の entry と空の入力 | 二つの結果が同じ | I3 |
| `Fixture.Differential` の entry と長さ 64 の入力 | 二つの結果が同じ | I3 |

## 受けいれ条件

- **A1**: `cabal test peg-codegen:fuzz` が、回帰のケースと、I1〜I3 のプロパティをそれぞれ 2,000 ケース通る。
- **A2**: 時間かアロケーションの上限を超えたケースを、`fuzz` が失敗にし、どのケースかを出力する (手で確かめる、テスト設計の T5)。
- **A3**: `nightly-fuzz.yml` を `workflow_dispatch` で一度動かし、三つのプロパティが 100,000 ケースを 120 分以内に終える (手で確かめる、テスト設計の T6)。
- **A4**: 仕様書の英語版と日本語版に、fuzzing の節があり、この ADR へのリンクを持つ。

## テスト設計

- **T1** (I1): `ADR 0121 I1: grammar loading ends within the limits without an exception on any text` を書く。
  境界の表の I1 の行は、乱数の前に固定のケースとして確かめる。
- **T2** (I2): `ADR 0121 I2: the interpreter ends within the limits without an exception on any input` を書く。
  境界の表の I2 の行は、乱数の前に固定のケースとして確かめる。
- **T3** (I3): `ADR 0121 I3: the interpreter agrees with the generated parsers of the differential grammars on random inputs` を書く。
- **T4** (A1): `ADR 0121 A1: the regressions pass` を書き、回帰のディレクトリのケースをすべて確かめる。
  ディレクトリが空のときも通る。
- **T5** (A2): 上限を 1 ミリ秒と 1 バイトにした版を一時的に作り、`%module M` と `S <- 'a'` の文法が、時間とアロケーションのそれぞれで失敗になり、そのケースが出力されることを確かめる。
  確かめた後に元に戻す。
- **T6** (A3): マージの後に `gh workflow run nightly-fuzz.yml` で一度動かし、かかった時間と結果をプルリクエストに記録する。
- **T7**: `scripts/fuzz-issue.test.mjs` で、`fuzz-issue.mjs` が、失敗で issue を作り、既存の issue にはコメントを足し、成功で閉じることを確かめる。
  手で動かした実行で issue を書かないことは、スクリプトではなく、`nightly-fuzz.yml` の `notify` のジョブの `if: always() && github.event_name == 'schedule'` で決める (`nightly-proofs.yml:30` と同じ形)。

テストは先に書き、生成器とプロパティが無い状態で失敗することを確かめてから実装する。

## トレードオフ

- **カバレッジの導きが無い**: 生成器が作れない形の入力は見つからない。
  記法の文字に寄せた乱文字列、リポジトリの文法の変異、入れ子の深い文法の三つを混ぜて、浅い誤りと深い誤りの両方に届かせる。
- **割り込めないループ**: `timeout` とアロケーションの上限は、どちらも非同期の例外で止める。
  メモリを確保しないループは、どちらでも止められない。
  そのときは、PR では 30 分、定期の実行では 120 分の `timeout-minutes` で止まり、失敗として見える。
  ただし、どのケースで止まったかはログからしか分からない。
- **5 秒の上限**: 負荷の高いランナーでは、正しいケースが 5 秒を超えることがありうる。
  生成する文法と入力を 4096 バイト以下に抑え、上限との差を大きく取る。
  PR で一度でも超えたら、そのケースを回帰に置いて調べる。
- **PR の時間**: PR ごとに 6,000 ケースぶん CI が延びる。
  シードを固定して、PR の結果が入力を変えない限り同じになるようにした。
  新しい入力を探すのは、定期の実行に任せる。
- **peg-lsp への依存**: I1 のために、peg-codegen のテストが peg-lsp に依存する。
  `interpreted` を peg-grammar に移せば依存は要らないが、公開の API を変えることになるので、この ADR ではしない。

## 参考文献

- [ADR 0013](0013-roadmap-toolchain-memo.md): プロパティテストに tasty-quickcheck を使う
- [ADR 0080](0080-fixes-of-the-security-audit-of-2026-11-07.md): 式の入れ子の深さの上限と数え方
- [ADR 0090](0090-grammar-interpreter-without-ghc.md): インタープリターと、生成したパーサーとの比べ合わせ
- [ADR 0109](0109-run-the-lean-proofs-nightly.md): 定期の実行と issue の作り方
- `docs/audits/2026-11-06-security-audit.md`、`docs/audits/2026-11-07-security-audit.md`、`docs/audits/2026-11-08-security-audit-recheck.md`
- QuickCheck: https://hackage.haskell.org/package/QuickCheck
- tasty-quickcheck: https://hackage.haskell.org/package/tasty-quickcheck
