# peg-hs への貢献

この文書は peg-hs の開発の進め方を定める。
日本語版（この文書）を正とする。
英語版（[CONTRIBUTING.md](CONTRIBUTING.md)）は翻訳であり、内容が食い違う場合は日本語版に従う。

peg-hs のリリース候補は、GitHub の [Releases](https://github.com/tett23/peg-hs/releases) で配布している。
最新の版は Releases を見てほしい。
Hackage にはまだ公開していない。
Hackage には、rc が取れた `v0.1.0` から上げる（[ADR 0044](docs/adr/0044-release-v0-1-0.md)、[ADR 0058](docs/adr/0058-no-hackage-candidates-for-pre-releases.md)）。

## 開発の環境

コンパイラとビルドツールは、ghcup が recommended とする版を使う（[ADR 0013](docs/adr/0013-roadmap-toolchain-memo.md)）。
いまは GHC 9.10.3 と cabal-install 3.16.1.0 である。
`cabal.project` が `with-compiler: ghc-9.10.3` で GHC の版を固定している。

```sh
ghcup install ghc 9.10.3
ghcup install cabal 3.16.1.0
```

ghcup の既定の `cabal` は、新しい版に切り替わっていることがある。
ghcup は版ごとの実行ファイル（`cabal-3.16.1.0`）も置くので、既定が切り替わっている場合は、この文書のコマンドの `cabal` を `cabal-3.16.1.0` に読みかえる。
[mise](https://mise.jdx.dev/) を使う場合は、リポジトリの `mise.toml` が ghcup の `~/.ghcup/bin` をプロジェクトの `PATH` に加える。

パッケージが対応する GHC は 9.10、9.12、9.14 である（[ADR 0045](docs/adr/0045-fixes-before-v0-1-0.md)）。
CI で確かめるのは、ghcup の recommended の版（9.10.3）だけである。各 `.cabal` の `tested-with` にも、この版だけを書く。
9.12 と 9.14 は v0.1.0-rc2 まで CI で確かめていたが、CI の実行の上限のため、いまは確かめていない（[ADR 0057](docs/adr/0057-recommended-ghc-only.md)）。
開発で使うのは 9.10.3 だけでよい。
9.12 と 9.14 で確かめるときは、その版の GHC を入れて `cabal build -w ghc-9.14.1 all` のように版を指定する。
recommended の版が変わったときは、`cabal.project` の `with-compiler`、CI の `GHC_VERSION`、各 `.cabal` の `tested-with` を同じコミットで変える。

clone した後に、[adr-guard](https://github.com/tett23/adr-guard) を入れ、git のフックを有効にする。
adr-guard は、コミットした ADR とベンチマークの記録が変わっていないことを検査する道具である（「ADR と adr-guard」の節）。

```sh
cargo install --git https://github.com/tett23/adr-guard --tag v0.14.0
git config core.hooksPath .githooks
```

`git config core.hooksPath .githooks` は clone ごとに要る。
adr-guard の版は、CI（`.github/workflows/adr.yml`）の版にそろえる（[ADR 0127](docs/adr/0127-update-adr-guard-to-v0.14.0.md)）。

エディタの文法のテスト（「エディタの文法のテスト」の節）には Node の LTS が要る。

## ビルドとテスト

すべてのパッケージをビルドし、すべてのテストを動かすには、リポジトリの直下で次を実行する。
適合性テスト、fuzzing、peg-cli のテストの一つは、コミットしていない適合性テストのデータを読む。最初の行で、それを `conformance/data/` に取得する（「適合性テストのデータ」の節）。

```sh
for lang in json toml lua commonmark; do scripts/fetch-conformance.sh "$lang"; done
cabal build all
cabal test all
```

テストスイートは、中のテストを並列に動かす。
そのため、テストはほかのテストと共有しないファイルとディレクトリを使う（[ADR 0039](docs/adr/0039-faster-ci.md)）。

最も時間のかかる peg-grammar-test は、オプション `--shard i/n` で n 個に分けたうちの i 番めだけを動かせる（[ADR 0042](docs/adr/0042-shard-peg-grammar-test.md)）。
CI はこれで三つのジョブに分けている。

```sh
cabal test peg-grammar --test-options='--shard 1/3'
```

分けた各部分の時間をそろえるため、事例が 300 件以上で、CI で 10 秒以上かかるプロパティテストは、`packages/peg-grammar/test/Shard.hs` の `chunkedProperty` で複数のテストに分ける。
一つのプロパティが一つのテストのままだと、それを含む部分だけが長くなるためである。

テストの一部は、パッケージの外のファイル（ほかのパッケージの文法、`editors/test` など）を読む。
ソースのアーカイブ（sdist）から展開したパッケージには、それらのファイルがない。
そのとき、これらのテストは失敗せずに飛ばし、`skipped:` で始まる行で理由を報告する（[ADR 0046](docs/adr/0046-docs-cli-and-ci-before-v0-1-0.md)）。
CI の `sdist` のジョブは、この行の数を数えて表示する。
パッケージの外を読むテストを加えるときは、同じ形で飛ばすようにする。

公開する四つのライブラリ（peg-runtime、peg-grammar、peg-codegen、peg-lsp）は、公開モジュールのすべてを Haddock で文書化する（[ADR 0044](docs/adr/0044-release-v0-1-0.md)）。
CI と同じ検査を手元で動かすには、次を実行する。
網羅率が 100% でないモジュールがあれば失敗する。

```sh
cabal haddock peg-runtime peg-grammar peg-codegen peg-lsp 2>&1 | scripts/haddock-coverage.sh
```

CommonMark の適合性テストは、結果を調べるためのオプションを取る。
`--show N` は例 N の入力、期待する出力、実際の出力を表示し、`--report FILE` は節ごとの結果を Markdown で書き出し、`--accept` はいま通る例の一覧を記録し直す。
このテストは、`scripts/fetch-conformance.sh commonmark` で取得した仕様を読む。

```sh
scripts/fetch-conformance.sh commonmark
cd conformance && $(cabal list-bin peg-conformance:test:commonmark-conformance) --show 5
```

## 生成物の再生成

生成したモジュールは、リポジトリにコミットする。
対象は、codegen の fixture、適合性テストの文法から生成したパーサー、記法の自己記述のパーサー、ラベルを外した変種、`peg-hs label` でラベルを挿入した JSON の文法（[ADR 0054](docs/adr/0054-automatic-label-insertion.md)）である。
テストが、コミットした生成物と生成器の現在の出力が一致することを検査する。
生成器か文法を変えたら、次で生成し直す。

```sh
scripts/regen-fixtures.sh
```

既定の `cabal` が切り替わっている場合は、`CABAL=cabal-3.16.1.0 scripts/regen-fixtures.sh` のように使う `cabal` を指定する。
このスクリプトは最後に `scripts/embed-runtime.py` を動かし、`peg-hs parse` が使う peg-runtime のソース（`packages/peg-cli/app/Embedded.hs`）を書き直す（[ADR 0036](docs/adr/0036-parse-command.md)）。
peg-runtime のソースを変えたときも、このスクリプトを動かす。
`Embedded.hs` が古いと、peg-cli のテストが失敗する。

記法の構文解析器は、記法自身の文法（`packages/peg-grammar/grammar/Peg.hpeg`）から生成している（[ADR 0027](docs/adr/0027-switch-to-self-hosted-parser.md)）。
記法に構文を加え、その構文を `Peg.hpeg` 自身で使う場合は、二回に分けて生成し直す。
いまの生成器はその構文を読めないので、一度に変えると `Peg.hpeg` を生成できないためである。

1. 構文を受理する規則を、その構文を使わずに `Peg.hpeg` に加え、`scripts/regen-fixtures.sh` で生成し直す
2. `Peg.hpeg` でその構文を使い、新しい生成器でもう一度 `scripts/regen-fixtures.sh` を動かす

リポジトリの文法は `peg-hs fmt` で整形してからコミットする（[ADR 0032](docs/adr/0032-grammar-formatter.md)）。
`peg-hs lint` の警告も残さない（[ADR 0033](docs/adr/0033-grammar-linter.md)）。
引数を付けないと、どちらも現在のディレクトリの下のすべての `.hpeg` を対象にする。
CI は、リポジトリの直下で次の二つを動かす。

```sh
$(cabal list-bin exe:peg-hs) fmt --check
$(cabal list-bin exe:peg-hs) lint
```

Lua の適合性テストの期待する出力は、参照実装の Lua 5.5.1 で作っている。
作り直すときだけ Lua 5.5.1 が要る。

```sh
conformance/lua/golden/regen.sh
```

## ADR と adr-guard

peg-hs の変更は、設計の決定を記録した ADR（Architecture Decision Record）から始める。
ADR は `docs/adr/` に置く。

### ADR を書く

- 実装に入る前に ADR を書く。ADR のない機能の追加や仕様の変更は受け付けない
- ファイル名は `NNNN-kebab-case.md` とする。`NNNN` は既存の ADR に続く連番、その後ろは内容の分かる英語の名前である
- ADR は日本語で書く。ステータスの行は `Status: proposed` とする
- 次の節を含める。データ構造やアルゴリズムを変える場合はその節を、検討の経緯として残すべきことがあればその節を加える

```
# ADR NNNN: タイトル

Status: proposed

## 文脈

## 実装すること

## 実装しないこと

## テスト設計

## トレードオフ
```

### レビューと採択

- 書いた ADR はコミットせず、レビューを受ける
- 採択されたら、まず `Status: proposed` のままコミットし、後のコミットでステータスを `accepted` にする。新しい ADR をほかのステータスでコミットすると、adr-guard が拒否する（[ADR 0100](docs/adr/0100-adr-guard-v0.13.1.md)）
- 採択したがまだ実装していない ADR（実装を複数の pull request に分けるときなど）は、ステータスを `accepted-pending` にし、実装を終えたら `accepted` に変える。`adr-guard unimplemented` で、ステータスが `accepted-pending` の ADR を一覧できる（[ADR 0060](docs/adr/0060-adr-guard-v0.8.3.md)、[ADR 0100](docs/adr/0100-adr-guard-v0.13.1.md)）
- 記法を変える ADR を採択するときは、同じコミットで `docs/syntax.md` と `docs/syntax.en.md` の両方を更新し、両方の冒頭の「反映している ADR」の一覧に加える
- ADR で仕様が変わったら、仕様書（英語版の `docs/specifications.md` と日本語版の `docs/specifications.ja.md`）と README（英語版と日本語版）も、同じプルリクエストで同時に更新する。この四つは main で常に最新でなければならない（[ADR 0106](docs/adr/0106-english-specification-with-a-japanese-translation.md)）
- 開発の進め方が変わったら、この文書（日本語版と英語版）も同時に更新する

### コミットした ADR は変えない

- コミットした ADR は、ステータスの行の変更とリンクだけの変更（リンクの追加、削除、リンク先の変更）を除いて変更できない。pre-commit のフックと CI の `adr` のジョブで adr-guard が検査する
- ADR は、行頭が `Status:` のステータスの行をちょうど一つ持つ。ステータスの行が無い ADR と二つ以上ある ADR は、adr-guard が拒否する（[ADR 0043](docs/adr/0043-adr-guard-v0.8.0.md)）
- ステータスの行は `Status: <トークン>` の形で書く。トークンは `proposed`、`accepted`、`accepted-pending`、`rejected`、`discarded`、`deprecated`、または `superseded [<変更の JSON 配列>]` である。変更は `{"by":[<修正した ADR のリポジトリのルートからのパス>],"part":<変更した部分の名前か null>}` の形で書く（[ADR 0100](docs/adr/0100-adr-guard-v0.13.1.md)）
- pre-commit のフックと CI の `adr` のジョブは、ステータスの行の状態遷移（`proposed` から `accepted` へ、`accepted` から `superseded` へ、など）を検査する。この検査は `--allow-status`、`ADR_GUARD_ALLOW`、コミットのトレーラーでは免除されない（[ADR 0100](docs/adr/0100-adr-guard-v0.13.1.md)）
- 決定を変えたいときは、変更する内容の新しい ADR を書く。元の ADR のステータスの行を `Status: superseded [{"by":["docs/adr/NNNN-....md"],"part":"（変更した部分）"}]` のように書き換える
- ADR を破棄するときは、ステータスを `discarded` にし、理由を仕様書の二つの版（`docs/specifications.md` と `docs/specifications.ja.md`）の両方に書く
- 実装の過程で ADR のとおりにできなかった点や、ADR と違う形にした点は、それを記録する ADR を書く（例：[ADR 0015](docs/adr/0015-implementation-deviations.md)、[ADR 0025](docs/adr/0025-lua-toml-implementation-deviations.md)、[ADR 0029](docs/adr/0029-label-safety-implementation-deviations.md)）

### ADR へのリンク

文書（`.md`）の中の ADR の参照（`ADR 0001` の形）には、ADR のファイルへのリンクを付ける。
adr-guard がリンクの有無を検査する。
ADR を書いた後と文書を更新した後は、リポジトリの直下で次を実行し、リンクの無い参照をリンクに置きかえる。

```sh
adr-guard links --fix
adr-guard links
```

`adr-guard links` が終了コード 0 で終われば、すべての参照にリンクがある。

ほかのリポジトリの ADR への参照（Golem の `golem-parser ADR 0002` など）は、修飾子（`golem-parser`）をリンクのテキストに含めた外部リンク `[golem-parser ADR 0002](https://github.com/tett23/golem/blob/main/docs/golem-parser/adr/0002-parser-on-peg-hs.md)` にする。
adr-guard は `-` を含む修飾子をこのリポジトリのモジュールの ADR とみなし、そのディレクトリが無い参照と、リンクの外に出た修飾子を報告する（[ADR 0076](docs/adr/0076-adr-guard-v0.10.0.md)）。

### 変えない記録

ベンチマークの記録（`docs/benchmarks/`）、適合率のスナップショット（`docs/conformance/`）、言語サーバーの手での確認の記録（`docs/editors/`）は、コミットした後に変更しない。
新しい結果は、新しいファイルとして加える。
このうち adr-guard が変更を拒否するのは `docs/benchmarks/` だけで、リンクの付与も拒否する（[ADR 0043](docs/adr/0043-adr-guard-v0.8.0.md)）。
`docs/conformance/` と `docs/editors/` は検査しないので、レビューで確かめる。

## 実装の決まり

### テストを先に書く

- ADR のテスト設計に書いたテストを先に書き、失敗することを確かめてから実装する
- 自動テストを書けない変更（設定の値など）は、ADR のテスト設計に確かめ方を書き、実装の後に実際に動かして確かめる
- 実行時間に上限のないテストを書かない。計算量の検査は、退行したときに数秒で失敗する大きさの入力で書く。指数の時間がかかる入力は、終わらないテストではなく失敗として現れるようにする

### peg-runtime の互換と PVP

パッケージの版は PVP に従う。
生成したモジュールは peg-runtime の内部のモジュール `Peg.Runtime.Internal` を import する。
`Peg.Runtime.Internal` は利用者が直接使うものではないが、その変更は生成済みのモジュールを壊しうるので、PVP の上でメジャーの変更として扱う（[ADR 0046](docs/adr/0046-docs-cli-and-ci-before-v0-1-0.md)）。

生成したモジュールの先頭のコメントには、そのモジュールが要る peg-runtime の版の範囲（`peg-runtime >=0.1 && <0.2` の形）が入る。
範囲は peg-codegen の `Peg.Codegen` の定数 `runtimeVersions` が持つ。
`Peg.Runtime.Internal` を変えて生成したモジュールとの互換が崩れるときは、この範囲を上げ、`scripts/regen-fixtures.sh` で生成物を作り直す。
peg-codegen のテストは、この範囲が `peg-codegen.cabal` の peg-runtime の依存の範囲と一致することを検査する。

### 依存

- ライセンスに問題がなく、再実装が容易なものは、依存に加えず再実装する。必要な機能が限られている場合は、その機能だけを実装してよい
- 再実装したものには、元の実装のテストを参考にして十分なテストを書く

### 適合性テストのデータ

外部のテストデータは、コミットしない（[ADR 0123](docs/adr/0123-fetch-conformance-data-instead-of-committing.md)）。
`conformance/<言語>/SOURCE` に、取得元、版、アーカイブの SHA-256、ライセンスを書く。`scripts/fetch-conformance.sh <言語>` が、アーカイブを取得して確かめ、Git が無視する `conformance/data/<言語>/` に展開する。
アーカイブは `~/.cache/peg-hs-conformance` に残るので、二度目の取得はネットワークを使わない。
データを変えるときは、`conformance/data/` の下のファイルではなく、`SOURCE` を変える。
例外は WHATWG の文字参照の表（`conformance/data/whatwg-entities/`）で、`SOURCE` と `LICENSE` とともにコミットしたまま残す。

### 文書の言語

- ADR は日本語で書く
- 仕様書は、英語版（`docs/specifications.md`）と日本語版（`docs/specifications.ja.md`）の両方を置く。英語版を正とし、二つの版が食い違うときは日本語版を英語版に合わせて直す。ADR から仕様書へのリンクは英語版を指す（[ADR 0106](docs/adr/0106-english-specification-with-a-japanese-translation.md)）
- 記法の解説は、日本語版（`docs/syntax.md`）と英語版（`docs/syntax.en.md`）の両方を置く
- 公開するモジュールの Haddock は英語で書く
- 各パッケージの `CHANGELOG.md` とリリースノートは英語で書く
- README とこの文書は、英語版と日本語版の両方を同じ内容で更新する

## コミットの書き方

- コミットは、内容のまとまりごとに分ける。ADR、実装、テスト、文書の更新を、それぞれ独立したコミットにすることが多い
- コミットの件名と本文は英語で書く（[ADR 0046](docs/adr/0046-docs-cli-and-ci-before-v0-1-0.md)）
- 件名は `type(scope): description` の形にする。`type` は `feat`、`fix`、`test`、`docs`、`refactor`、`ci` など、`scope` は変更した場所（パッケージの名前か、`editors`、`conformance`、`adr`、`benchmarks` など）で、複数の場所にまたがるときは省いてよい
- 件名の末尾に、関係する ADR の番号を `(ADR 0046)` の形で添える

```
feat(cli): take --name=value in every option that takes a value (ADR 0046)
```

- main に対する rebase はしない。API キーなどの秘密を誤ってコミットした場合だけを例外とする
- ブランチは、マージするまでは rebase してよい。マージは常に `--no-ff` で行う

## CI のジョブ

CI は十三のワークフローからなる。
そのうち `.github/workflows/proofs.yml` は、`verification/check.sh` で Lean の証明を検査する再利用のワークフローで、`ci.yml`、`release.yml`、`nightly-proofs.yml` から呼ばれる（[ADR 0109](docs/adr/0109-run-the-lean-proofs-nightly.md)）。

`.github/workflows/ci.yml` は、main への push と pull request で動く。
pull request に続けて push すると、前の push の実行は止まる。

最初の **changes** のジョブは、`scripts/ci-changes.mjs` で、変更がビルドとテストを要るかを判定する（[ADR 0101](docs/adr/0101-run-ci-for-documents-that-tests-read.md)）。
pull request ではマージベースからヘッドまでの差分を、main への push では push の前のコミットからの差分を見る。
差分のパスが文書（`docs/` の下と `.md` のファイル）だけで、そのどれもが入力の一覧に無いとき、ビルドとテストのジョブを飛ばす。
入力の一覧は、文書のうちビルドかテストが読むもので、いまは次のとおりである（`*` は `/` を含まない一つの名前に合う）。

- `docs/syntax.md`、`docs/syntax.en.md`、`README.md`、`README.ja.md`：記法の解説と README の例をテストが読む
- `editors/README.md`：エディタの文法の写しに入る
- `conformance/commonmark/tabs/*.md`：CommonMark のタブの検査の入力
- `docs/audits/2026-11-07-inj-module.hpeg.txt`：peg-cli のテストが読む
- `packages/*/CHANGELOG.md`：パッケージのソースのアーカイブに入る
- `docs/budgets.md`：予算の値をテストが読む（[ADR 0102](docs/adr/0102-judge-performance-budgets-in-ci.md)）

テストかビルドに文書を読ませる変更では、同じ変更で、そのパスを `scripts/ci-changes.mjs` の入力の一覧に足す。
一覧のパスを読むテストかビルドを消す変更では、同じ変更で、そのパスを一覧から除く。
また、`scripts/ci-changes.mjs --languages` で、言語の適合性テストが要るかを判定する。`conformance/` か `packages/` の下のパス、`scripts/conformance-languages.sh`、`scripts/fetch-conformance.sh`、`.github/workflows/ci.yml` のどれかが変わったときに要る。要るときは、`scripts/fetch-conformance.sh` のテスト（`scripts/fetch-conformance.test.mjs`）も動かす（[ADR 0114](docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md)）。
判定のコマンドが失敗すると、**changes** と **ci** のジョブも失敗する。
**ci** のジョブは、ほかのジョブの結果をまとめ、main の必須の検査になる（[ADR 0072](docs/adr/0072-required-checks-for-auto-merge.md)）。

- **haskell**：すべてのパッケージをビルドし、リポジトリの文法の `peg-hs fmt --check` と `peg-hs lint`、六つのパッケージの版の一致（`python3 scripts/versions.py check`）、各パッケージの `cabal check` を検査する
- **test-grammar-1、test-grammar-2、test-grammar-3**：peg-grammar-test を `--shard 1/3` から `--shard 3/3` に分けて動かす（[ADR 0042](docs/adr/0042-shard-peg-grammar-test.md)）
- **test-conformance**：JSON、TOML、Lua、CommonMark のデータを `scripts/fetch-conformance.sh` で取得し（4 つの `SOURCE` を鍵として一つにキャッシュする）、適合性テスト（Lua、TOML、JSON、CommonMark）と計算量のテストを動かす（[ADR 0123](docs/adr/0123-fetch-conformance-data-instead-of-committing.md)）
- **test-packages**：peg-cli のテストが読む JSON のデータを取得し、peg-cli、peg-lsp、peg-codegen、peg-runtime、peg-wasm のテストを動かす
- **fuzz**：入力が種になる JSON、TOML、Lua のデータを取得し、文法の読み込みとインタープリターの fuzzing である peg-codegen のテストスイート `fuzz` を、`packages/peg-codegen/test/fuzz/regressions/` のケースの後に、`ci.yml` の固定のシード `FUZZ_SEED` からプロパティごとに 2,000 ケース動かす。30 分で止まる（[ADR 0121](docs/adr/0121-fuzzing-of-grammar-loading-and-the-interpreter.md)）
- **haddock**：公開する五つのライブラリの Haddock を生成し、公開モジュールがすべて文書化されていることを `scripts/haddock-coverage.sh` で検査する（[ADR 0044](docs/adr/0044-release-v0-1-0.md)）
- **sdist-1** から **sdist-3**：それぞれ、公開する六つのパッケージの sdist を作り、展開したものだけでビルドとテストを行う。peg-grammar-test を `--shard i/3` で三つに分けて動かし、`sdist-2` はほかの四つのスイートも動かす。飛ばしたテストの数と理由を表示する（[ADR 0046](docs/adr/0046-docs-cli-and-ci-before-v0-1-0.md)、[ADR 0051](docs/adr/0051-shard-tests-from-source-tarballs.md)）
- **hooks**：peg-hooks を使う利用者のパッケージの例（`examples/hooks/`）を、`examples/hooks/test.sh` でビルドして動かす。文法を変えたときと変えないときの再ビルド、文法の誤り、アクションの型の誤り、`%module` と違うモジュールの名前、`cabal check`、`cabal sdist` を確かめる。最初のビルドで Cabal をビルドするので時間がかかる（[ADR 0085](docs/adr/0085-generate-modules-in-the-build-with-setup-hooks.md)）
- **peghs-ubuntu-latest、peghs-macos-latest**：`scripts/build-peghs.sh` で libpeghs の静的ライブラリと動的ライブラリを作り、それぞれで `packages/peg-clib/test/` の C のテストを動かす（`scripts/test-peghs.sh`）。結果を `peg-hs parse --interpret --ignore-predicates` と `packages/peg-clib/test/expected/` と比べる。`examples/peghs-c/test.sh` は、例を二つのライブラリのそれぞれとリンクし、`lib/shared/` の写しから動かす。Linux では、TOML、Lua、CommonMark のデータを取得した後に、TOML と CommonMark の適合性テストの正しい入力の全てで `peghs_parse` が 0 か 1 を返し、Lua の入力の全てで 0 を返し、Lua の文法が警告なしで読めることを確かめる（`scripts/conformance-peghs.sh`）（[ADR 0113](docs/adr/0113-c-library-of-the-grammar-interpreter.md)、[ADR 0114](docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md)）。また、インタプリタが無視する述語を持つ文法を `codes.c` が拒むこと、`scripts/conformance-languages.sh` のテスト、`conformance/lua/cases/` の入力を確かめる。インタプリタの結果を変える変更の後は、`scripts/build-peghs.sh` で作ったディレクトリ `LIBPEGHS` で `UPDATE=1 PEG_HS=peg-hs scripts/test-peghs.sh LIBPEGHS shared` を動かし、期待のファイルを書き直す。`GHC` は、ライブラリを作った ghc を指す。`packages/peg-clib/test/rts.c` は、その RTS のヘッダーを読む（既定は `ghc`。[ADR 0135](docs/adr/0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md)）
- **conformance-rust、conformance-scala3、conformance-fsharp、conformance-koka、conformance-idris2、conformance-ocaml**：matrix のジョブ `conformance-languages` で、言語の適合性テストが要る変更で動く。それぞれ libpeghs と `peg-hs` を作り、`conformance/<言語>/SOURCE` のテストのファイルを `scripts/fetch-conformance.sh` で取得し（`SOURCE` を鍵としてキャッシュする）、`scripts/conformance-languages.sh --snapshot` を動かす。出力はジョブの summary と成果物 `conformance-<言語>` に置き、`docs/conformance/<言語>/` の記録はそれから作る。文法を読めないか警告があるとき、`cases/` の入力が期待した戻り値か CST の形を返さないとき、取得に失敗したとき、0、1、2 のほかを返す入力があるとき、最初の 20 の入力で `codes.c` と `peg-hs parse --interpret` が食い違うときに失敗する。`manifest.tsv` の期待と違う入力では失敗しない（[ADR 0114](docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md)）
- **editors**：エディタの文法のテストを動かし、コミットした tree-sitter のパーサーが最新であることを確かめる（[ADR 0034](docs/adr/0034-syntax-highlighting.md)）
- **wasm**：固定した ghc-wasm-meta の `nix shell` の中で `scripts/build-wasm.sh` により wasm の reactor をビルドし、ネイティブの `peg-hs` もビルドして、`wasm/test` の Deno のテストを動かす（[ADR 0078](docs/adr/0078-grammar-analysis-in-wasm.md)、[ADR 0079](docs/adr/0079-stub-wasi-imports-outside-the-contract.md)）
- **lsp-latency**：pull request で動く。計測に影響する変更（`scripts/lsp-monitor-changes.mjs` の `shouldMeasure`）があれば、ヘッドと、`SOURCE` があればベースのために Lua と CommonMark のデータを取得し、ベースとヘッドを同じ実行環境で `scripts/lsp-measure.sh` により測り、ヘッドの言語サーバーの編集応答時間の 12 件の中央値のどれかが 16 ms を超えるか、12 件がそろわないと失敗する。ベースの値は比べるためだけにジョブサマリーに出す。計測に影響する変更が無ければ、測らずに成功する。両版のビルドと計測で、十数分かかる見込みである（[ADR 0102](docs/adr/0102-judge-performance-budgets-in-ci.md)）
- **proofs**：証明の検査が要る pull request（`scripts/ci-changes.mjs` の `needsProofs`）で `proofs.yml` を動かす。要るのは、`verification/` の下の文書でないパスか、`proofs.yml` を変えるときである。ほかの pull request と main への push では飛ばす。検査には 1 時間半から 2 時間かかる（[ADR 0109](docs/adr/0109-run-the-lean-proofs-nightly.md)）

テストのジョブ（`test-*`）の中では、スイートを一つずつ動かす。
各スイートが実行環境のすべてのコアを使えるようにするためである（[ADR 0041](docs/adr/0041-split-test-jobs-and-cores.md)）。
新しいテストスイートは、`docs/benchmarks/` の最新の CI の時間をもとに、ジョブの時間がそろうジョブに加える。

`.github/workflows/adr.yml` の **adr** のジョブは、文書だけの変更も含むすべての変更で動き、adr-guard で ADR とベンチマークの記録、ADR の番号の重複を検査する（[ADR 0076](docs/adr/0076-adr-guard-v0.10.0.md)）。
adr-guard の後に、`scripts/check-specification-translation.sh` のテストとスクリプトを動かす。スクリプトは、仕様書の二つの版が同じ ADR へのリンクと、フェンスの外の同じ見出しの段を持つこと、マージの基点から（main への push では前のコミットから）の変更が二つの版の一方だけを変えないことを確かめる（[ADR 0106](docs/adr/0106-english-specification-with-a-japanese-translation.md)）。

`.github/workflows/lsp-latency.yml` は、main への push のうち計測に影響する変更（`shouldMeasure`）を含むもので、Lua と CommonMark のデータを取得し、`scripts/lsp-measure.sh` により言語サーバーの編集応答時間を測る。
中央値が 16 ms を超えたケースを、一つの issue にまとめる。
マージは止めない（[ADR 0099](docs/adr/0099-open-an-issue-for-lsp-median-latency.md)）。

`.github/workflows/nightly-proofs.yml` は、毎日 18:00 UTC（日本時間の 3:00）に、main の先端の Lean の証明を `proofs.yml` で検査する。
手でも動かせる。
Haskell のソースや文法の変更は、`verification/` を変えずに証明を壊すことがあるので、pull request で検査しなかったものをこの実行で見つける。
定時の実行が失敗すると、題 `Nightly Lean proofs fail on main` の issue を作るか、開いている issue にコメントする。
次に通った定時の実行が、その issue を閉じる。
マージは止めず、手で動かした実行は issue を書かない（[ADR 0109](docs/adr/0109-run-the-lean-proofs-nightly.md)）。

`.github/workflows/nightly-fuzz.yml` は、毎日 19:00 UTC（日本時間の 4:00）、証明の検査の 1 時間後に、JSON、TOML、Lua のデータを取得し、main の先端でテストスイート `fuzz` を、毎回新しいシードからプロパティごとに 100,000 ケース動かす。
手でも動かせる。
失敗したときは、縮めたケースとそれを再現するオプション `--quickcheck-replay=...` をジョブの要約に書き、ログを artifact `fuzz-log` に残す。
定時の実行が失敗すると、題 `Nightly fuzzing fails on main` の issue を作るか、開いている issue にコメントし、次に通った定時の実行がその issue を閉じる。
マージは止めず、手で動かした実行は issue を書かない（[ADR 0121](docs/adr/0121-fuzzing-of-grammar-loading-and-the-interpreter.md)）。

六つのワークフロー `.github/workflows/golden-<言語>.yml`（`rust`、`scala3`、`fsharp`、`koka`、`idris2`、`ocaml`）は、言語の参照実装で `conformance/<言語>/manifest.tsv` を作る。ブランチ `golden/<言語>` への push と手動の起動でだけ動き、プルリクエストでは動かない。それぞれ参照実装を入れ、`SOURCE` のテストを取得し、`conformance/<言語>/golden/make-manifest.sh` を二回動かして二つの一覧を `cmp` で比べ、一覧を成果物として上げる。期待を変えるときは、ブランチを push し（たとえば `git push -f origin HEAD:golden/koka`）、`gh run download` で成果物を取り、`manifest.tsv` をコミットし、ランの番号を `conformance/<言語>/README.md` に書く（[ADR 0114](docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md)）。

`.github/workflows/release.yml` は、`v` で始まるタグの push で動き、Release を作る。
内容は「リリースの手順」の節に書く。

## ベンチマークと性能

peg-hs は、[`docs/budgets.md`](docs/budgets.md) の予算のほかは、性能に絶対値の目標を置かない（[ADR 0007](docs/adr/0007-performance-discipline.md)、[ADR 0103](docs/adr/0103-performance-budgets-as-an-exception-to-adr-0007.md)）。
計測値は機械に依存するためである。
退行は、変更の前と後を同じ機械で計測して比べることで見つける。
CI で壁時計の時間を検査する性能は、予算だけである。
いまの予算は、言語サーバーの編集応答時間の二つである（[ADR 0102](docs/adr/0102-judge-performance-budgets-in-ci.md)）。
その値の 16 ms は、60 FPS の 1 フレームを近似した値である（[ADR 0103](docs/adr/0103-performance-budgets-as-an-exception-to-adr-0007.md)）。
予算の合否は、GitHub Actions の `ubuntu-latest` のランナーでの計測で決める。
開発の途中に手元で測って目安にしてよいが、手元の値は参考であり、CI の計測で満たすまでは予算を満たしたとしない。
手元では `scripts/lsp-budget.sh diagnostics` か `scripts/lsp-budget.sh semantic-tokens` で、その操作の 6 ケースの中央値の最大を ms で出せる（`CABAL=cabal-3.16.1.0` で cabal を選べる）。
新しい予算を置く ADR は、その予算を CI で測る方法と、どのイベントで測るかを同じ ADR で決め、予算を ADR の受けいれ条件と `docs/budgets.md` の両方に書く。

peg-runtime か peg-codegen に触れる変更では、変更の前後で次のベンチマークを動かして比べる。
ベンチマークは、最初の行で取得する Lua と CommonMark のデータを読む。

```sh
for lang in lua commonmark; do scripts/fetch-conformance.sh "$lang"; done
cabal bench peg-conformance
```

規則のメモ化を `%nomemo` で外す前には、メモの項目がどこに溜まるかを調べ、最大のメモリ使用量を別々のプロセスで比べる（[ADR 0017](docs/adr/0017-nomemo-implementation.md)）。

```sh
cd conformance && $(cabal list-bin peg-conformance:bench:peg-bench) --memo-report
```

性能に関わる決定の根拠にした計測と、CI の時間の計測は、`docs/benchmarks/` に日付を付けたスナップショットとして置く。
置いた後は変更しない（「変えない記録」の節）。

## エディタの文法のテスト

`editors/` には、TextMate の文法、tree-sitter の文法、VS Code の拡張機能がある（[ADR 0034](docs/adr/0034-syntax-highlighting.md)）。
テストは Node と tree-sitter の CLI（`npm ci` で入る）で動かす。

```sh
cd editors && npm ci && npm test
```

テストは、エディタの文法が記法自身の文法と同じ範囲（コメント、リテラル、文字クラス、アクション、規則名、ラベル）を見つけることを確かめる。
比べる相手の範囲は、peg-grammar のテストが `editors/test/ranges.txt` に書き出す golden である。
記法を変えたら、`editors/` の文法を直し、次で `ranges.txt` を書き直してから、エディタの文法のテストを動かす。

```sh
cabal test peg-grammar --test-options=--accept
```

TextMate の文法のトークンごとのスコープは、`editors/test/textmate.golden.txt` と比べる。
意図してスコープを変えたときは、`UPDATE=1 npm test` で書き直す。

tree-sitter の文法を変えたら、`npm test` が生成し直した `editors/tree-sitter-hpeg/src` もコミットする。
CI の `editors` のジョブは、生成し直した結果とコミットしたものに差がないことを確かめる。

## リリースの手順

リリースの範囲と手順は [ADR 0044](docs/adr/0044-release-v0-1-0.md) で決めている。

### 版とタグ

- 公開するパッケージは peg-runtime、peg-grammar、peg-codegen、peg-lsp、peg-cli、peg-hooks の六つで、すべて同じ版で出す（[ADR 0085](docs/adr/0085-generate-modules-in-the-build-with-setup-hooks.md)）
- タグは `v` に cabal の版の上の三つの桁を付けたもの（`v0.1.0`）とする。cabal の版の四つめの桁は、タグを伴わない出し直しに使う
- プレリリースのタグは `v0.1.0-rc1` のように `-` の後に印を付ける。対応する cabal の版は、`-` の前の三つの桁（`0.1.0.0`）である。PVP の版は rc を表せないためである
- `v` で始まるタグをリリースとし、`-` を含むタグはプレリリースとして扱う

### 1. 版を上げる

六つの `.cabal` の `version` と、パッケージ間の依存の範囲（`peg-runtime >=0.1 && <0.2` など）を、同じコミットで変える。
変えた後に、版がそろっていることを確かめる。

```sh
python3 scripts/versions.py check
```

`Peg.Runtime.Internal` の互換が崩れている場合は、`runtimeVersions` も上げて生成物を作り直す（「peg-runtime の互換と PVP」の節）。

### 2. CHANGELOG を書く

各パッケージの `CHANGELOG.md` に、版の見出し（`## 0.1.0.0` の形）を加える。
見出しの下は「Added」「Changed」「Removed」「Fixed」の項目に分け、英語で書く。
各変更に、それを決めた ADR への絶対リンク（`https://github.com/tett23/peg-hs/blob/main/docs/adr/...`）を添える。
プレリリースは見出しにしない。
`v0.1.0-rc1` の変更は `## 0.1.0.0` の下に書き、rc の間の修正も同じ見出しの下に足す。

### 3. タグを打つ

版の更新と CHANGELOG を main にマージし、main の CI が通っていることを確かめる。
Release のワークフローは Release を作る前に Lean の証明を検査し、そこで失敗すると、直してタグを打ち直すことになる。
夜間の証明の検査が通ったコミットにタグを打てば、この手戻りは避けられる（`gh run list --workflow nightly-proofs.yml`）。
タグの版が `.cabal` の版と一致することを手元で確かめてから、main のコミットにタグを打って push する。

```sh
python3 scripts/versions.py tag v0.1.0-rc1
git tag v0.1.0-rc1
git push origin v0.1.0-rc1
```

### 4. Release のワークフローを確かめる

タグの push で `.github/workflows/release.yml` が動き、次を行う。

- タグの版と六つの `.cabal` の版が一致することを確かめる。一致しなければ失敗し、Release を作らない
- 六つのパッケージの sdist と Haddock の tarball（Hackage にそのまま上げられる形）を作る。実行ファイルだけの peg-cli は `--haddock-executables` で作る（[ADR 0048](docs/adr/0048-release-commands-and-haddock-of-peg-cli.md)）
- `peg-hs` の実行ファイルを、Linux（x86-64）と macOS（arm64）で作る
- wasm の reactor `peg-hs.wasm` を `scripts/build-wasm.sh` で作る（[ADR 0078](docs/adr/0078-grammar-analysis-in-wasm.md)）
- タグのコミットの Lean の証明を `proofs.yml` で検査する。通らなければ Release を作らない（[ADR 0109](docs/adr/0109-run-the-lean-proofs-nightly.md)）
- `scripts/build-peghs.sh` で Linux（x86-64）と macOS（arm64）の libpeghs を作り、動的ライブラリを試験し、`libpeghs-<版>-<platform>.tar.gz` にまとめる（[ADR 0113](docs/adr/0113-c-library-of-the-grammar-interpreter.md)）
- GitHub の Release を作り、tarball、実行ファイル、libpeghs のアーカイブ、`peg-hs.wasm`、`SHA256SUMS` を添付して公開する。`-` を含むタグでは、プレリリースとして公開する
- Release の本文には、仮の本文として GitHub が自動で作るリリースノート（前のタグからマージした pull request の一覧）を入れる

同じタグでワークフローを再実行すると、既存の Release の添付を置き換える。
実行の様子と添付は、次で確かめる。

```sh
gh run list --workflow release.yml
gh run watch
gh release view v0.1.0-rc1
```

### 5. リリースノートを書く

リリースノートは、Release ができた後に、手元の Claude Code で書く。
CI の中では書かない（API の資格情報を CI に置かないため）。
Claude Code には、次の指示を、`TAG`（今回のタグ）と `PREV`（前のタグ）を置きかえて渡す。
`PREV` は、プレリリースでは直前のタグ（rc を含む）、正式な版では直前の正式な版のタグとする。

```
Write the release notes of peg-hs TAG and save them to release-notes.md
(outside the repository, or delete it afterwards; do not commit it).

Sources:
- the commits in `git log PREV..TAG`
- the pull requests merged in that range (`git log --merges PREV..TAG`,
  `gh pr list --state merged --base main`)
- the ADRs adopted in that range: `git diff --name-status PREV..TAG -- docs/adr/`,
  and the status lines that changed to 採択
- the CHANGELOG.md of each of the six packages (packages/*/CHANGELOG.md)

Format:
- English.
- Sections "Added", "Changed", "Removed" and "Fixed"; add other sections
  (for example "Documentation" or "CI") only when needed, and omit empty ones.
- Each item: one sentence on what changed for a user, then a link to its
  commit or pull request, and an absolute link to its ADR,
  https://github.com/tett23/peg-hs/blob/main/docs/adr/NNNN-name.md.
  Check that every ADR link points to an existing file.
- A section "Known limitations" with one line that links to
  https://github.com/tett23/peg-hs/blob/main/README.md#known-limitations
- A section "Assets" that names the attached files: the sdists and Haddock
  tarballs of the packages, the peg-hs executables for x86_64-linux and
  aarch64-macos, the libpeghs archives for the same platforms, peg-hs.wasm,
  and SHA256SUMS.

If there is no previous tag (the first release), do not list changes; write
the features of each package, each with absolute links to the ADRs that
decided it, following the CHANGELOGs.
```

書かれたリリースノートを人が読み、誤りを直してから、Release の本文を置き換える。

```sh
gh release edit v0.1.0-rc1 --notes-file release-notes.md
```

人が確かめることは、変更の分け方、各項目のコミットか pull request のリンク、ADR の絶対リンクが開けること、既知の制限へのリンクである。

### 6. Hackage に上げる

Hackage へのアップロードは、ワークフローでは行わない。
Hackage の資格情報を CI に置かないためである。
Release の添付を手元に落とし、チェックサムを確かめてから、人が `cabal upload` で上げる。

```sh
gh release download v0.1.0-rc1 --dir release
cd release
shasum -a 256 -c SHA256SUMS
```

`cabal upload` は、`--publish` を付けなければ候補（candidate）として上げる。
候補は Hackage 上で表示を確かめるためのもので、公開した版とは別に扱われる。
上げる順は、依存される側からとする（peg-runtime、peg-grammar、peg-codegen、peg-lsp、peg-cli、peg-hooks）。

```sh
cabal upload peg-runtime-0.1.0.0.tar.gz peg-grammar-0.1.0.0.tar.gz peg-codegen-0.1.0.0.tar.gz peg-lsp-0.1.0.0.tar.gz peg-cli-0.1.0.0.tar.gz peg-hooks-0.1.0.0.tar.gz
cabal upload --documentation peg-runtime-0.1.0.0-docs.tar.gz peg-grammar-0.1.0.0-docs.tar.gz peg-codegen-0.1.0.0-docs.tar.gz peg-lsp-0.1.0.0-docs.tar.gz peg-cli-0.1.0.0-docs.tar.gz peg-hooks-0.1.0.0-docs.tar.gz
```

候補のページで、モジュールの文書、各モジュールの先頭の説明と例、CHANGELOG、依存の表示を確かめる。

- **プレリリース（`v0.1.0-rc2` など）**：Hackage には何も上げない。候補も上げない。rc は GitHub の Release で配布し、Hackage での表示は正式な版の前に一度確かめれば足りるからである（[ADR 0058](docs/adr/0058-no-hackage-candidates-for-pre-releases.md)）
- **正式な版（`v0.1.0` など）**：候補として上げて確かめた後に、同じファイルを `--publish` を付けて上げ、公開する

```sh
cabal upload --publish peg-runtime-0.1.0.0.tar.gz peg-grammar-0.1.0.0.tar.gz peg-codegen-0.1.0.0.tar.gz peg-lsp-0.1.0.0.tar.gz peg-cli-0.1.0.0.tar.gz peg-hooks-0.1.0.0.tar.gz
cabal upload --publish --documentation peg-runtime-0.1.0.0-docs.tar.gz peg-grammar-0.1.0.0-docs.tar.gz peg-codegen-0.1.0.0-docs.tar.gz peg-lsp-0.1.0.0-docs.tar.gz peg-cli-0.1.0.0-docs.tar.gz peg-hooks-0.1.0.0-docs.tar.gz
```

正式な版を公開したら、README とこの文書の冒頭の状態の表示を、Hackage に公開した状態に合わせる。

### 言語サーバーの手での確認

VS Code、Neovim、Helix で、言語サーバーの診断、整形、定義への移動、ホバー、文書の記号、semantic tokens を手で確かめる。
確かめるのはリポジトリの持ち主で、都合のよいときに行う。
リリース（rc も含む）の条件にはしない。
確かめた結果（エディタとその版、確かめた機能、問題）は `docs/editors/` に記録として置き、コミットした後は変えない。
記録を置くコミットで、README のそのエディタの設定の例から「未確認」の表示を外す。

## ライセンス

peg-hs は MIT ライセンスである。
貢献した内容も MIT ライセンスで公開される。
