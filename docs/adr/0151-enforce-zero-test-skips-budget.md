# ADR 0151: テストのスキップ件数を 0 件の予算として強制する

Status: accepted-pending

## 文脈

テストスイートで環境変数や外部データの不足によりテストがスキップされると、実質的に検証されていない機能が CI を通過する危険がある。
実際、peg-hs の Haskell テストと Node.js テストの双方には、特定のファイルや環境変数が無いときにテストをスキップして成功扱いにする仕組みが複数存在する。
現在の CI にはスキップ件数の上限を機械的に判定する予算が存在せず、スキップが発生しても気づきにくい。

そこで、全テストスイートのスキップ合計件数を 0 件以下とする予算を新設し、計測スクリプトと CI での自動判定を導入する。
予算の一覧と計測コマンドの形は [ADR 0102](0102-judge-performance-budgets-in-ci.md) と `conformance-audit` スキルの決まりに合わせる。

## 調査した事項

リポジトリ内のテストと CI 設定を調査し、スキップが発生する箇所と現行の予算管理の仕組みを確かめた。

Haskell のテストスイートでは、`testCaseInfo` を用いて標準出力に `skipped:` で始まる行を出力する仕組みが 4 パッケージにある。
`packages/peg-cli/test/Main.hs:1284-1287`、`packages/peg-lsp/test/Main.hs:433-436`、`packages/peg-codegen/test/Main.hs:1440-1443` は `skippedWithout` 関数を定義し、対象パスが存在しないときに `"skipped: " <> file <> " is not in a source archive"` を返す。
同様に、`packages/peg-grammar/test/Main.hs:101-102`、`:721-724`、`:756-759` も、外部ディレクトリや文書が無いときに `testCaseInfo` で `"skipped: ... is not in a source archive"` を返す。

Node.js のテストスイートでは、`node:test` の `{ skip }` オプションにより環境変数や外部コマンドの不足時にテストをスキップする箇所が 4 ファイルある。
`scripts/conformance-languages.test.mjs:14-15` は `LIBPEGHS` と `PEG_HS` のいずれかが未設定のときに `skip` を設定し、全 11 件のテストをスキップする。
`editors/test/consistency.test.js:18-19` は `PEG_HS` 未設定時に 2 件、`editors/test/generated-textmate.test.js:11-12` は `PEG_HS` 未設定時に 9 件をスキップする。
`editors/test/generated-tree-sitter.test.js:14-19` は `PEG_HS` 未設定または `PATH` 上に `tree-sitter` CLI が無いときに `:163-272` の 12 件をスキップする。
また、`node --test --test-reporter=tap` で実行すると、スキップされたテストは `# SKIP` を含む TAP 行として出力されることを手元で確認した。

CI と予算一覧の現行構成は次のとおりである。
`docs/budgets.md:11-14` は見出し行 `| 名前 | 指標と単位 | 比較 | 値 | 計測のコマンド | ADR |` の表を持ち、`scripts/ci-changes.mjs:17` は `docs/budgets.md` を `inputs` に含めている。
`.github/workflows/ci.yml` では、`test`（`:144-230`）が `scripts/fetch-conformance.sh` でデータを取得した後に `cabal test -j1 --test-show-details=direct` を実行し、`editors`（`:824-857`）が `PEG_HS` を設定して `npm test` を実行している。
一方、`sdist`（`:332-391`）はソースアーカイブを展開してテストを実行し、`:390-391` で `grep -c 'skipped:' test.log` を表示するが、0 件であるかの判定は行っていない。
また、`conformance-languages`（`:722-821`）は文法ファイルが未実装の言語をジョブ単位でスキップする仕組みを持つ。
[ADR 0102](0102-judge-performance-budgets-in-ci.md) の「実装しないこと」では、当時 `bin/budget-check` の CI 導入を見送っていた。

## 実装すること

### 予算の一覧への追加

`docs/budgets.md` の表に次の 1 行を追加する。

`| テストのスキップ件数 | 全テストスイートのスキップ合計（件） | <= | 0 | \`scripts/test-skip-budget.sh\` | [ADR 0151 A1](adr/0151-enforce-zero-test-skips-budget.md) |`

この行により、リポジトリ内の全テストスイートにおけるスキップ件数の合計が 0 件以下であることを予算として定める。

### 計測スクリプト `scripts/test-skip-budget.sh`

`scripts/test-skip-budget.sh` を新規作成し、`bin/budget-check` と互換の計測コマンドとして振る舞わせる。
まず、`scripts/fetch-conformance.sh` を `json`、`toml`、`lua`、`commonmark` に対して実行し、適合性データが存在しないことによる `skippedWithout` の発生を防ぐ。
次に、`cabal build` で全テストスイートと `exe:peg-hs` および `peg-clib` をビルドし、`scripts/build-peghs.sh` で `libpeghs` を一時ディレクトリへ構築して `PEG_HS` と `LIBPEGHS` を設定する。

そのうえで、各テストスイートを実行してログを収集する。
Haskell のテストは `peg-grammar:test:peg-grammar-test`、`peg-conformance` の全スイート、`peg-cli:test:peg-cli-test`、`peg-lsp:test:peg-lsp-test`、`peg-codegen:test:peg-codegen-test`、`peg-runtime:test:peg-runtime-test`、`peg-wasm:test:peg-wasm-test` に対し、`cabal test -j1 --test-show-details=direct` を実行する。
Node.js のテストは、`scripts/*.test.mjs` に対して `node --test --test-reporter=tap` を実行し、`editors/` では `tree-sitter-cli` の `bin` を `PATH` に含めた状態で `npm run test:tree-sitter` と `node --test --test-reporter=tap test/*.test.js` を実行する。

最後に、収集したログからスキップ件数を集計し、合計の非負整数を標準出力の最終行に出力する。
Tasty のログからは `skipped:` に一致する行数を数え、Node test runner の TAP ログからは `# SKIP` に一致する行数を数えて合算する。
いずれかのテストコマンドが 0 以外の終了コードで失敗した場合や、集計処理が失敗した場合は、数を出力せずに 0 以外の終了コードで終了する。
また、集計ロジックは再利用と単体テストが容易な形として `scripts/test-skip-count.mjs`（仮称）に分離してよい。

### CI での判定と `bin/budget-check` 連携

CI での判定は、プルリクエストにおける即時判定と、`main` ブランチへの `push` 時における `bin/budget-check` 連携の 2 系統で行う。

プルリクエストおよび `push` で動く `.github/workflows/ci.yml` では、`test`、`peghs`、`editors` の各テスト実行でスキップ 0 件を強制する。
具体的には、`test` ジョブの `cabal test` ログに対して `skipped:` が 0 件であること、`peghs` ジョブの `conformance-languages.test.mjs` および `editors` ジョブの `node --test --test-reporter=tap` ログに対して `# SKIP` が 0 件であることを検査し、1 件以上あればジョブを失敗させる。
`ci` ジョブがこれらを `needs` に含めているため、プルリクエストでスキップが混入した場合はマージが止まる。

さらに、`main` への `push` 時には `conformance-audit` スキルの手順に従い、`budget-measure` と `budget-report` の 2 ジョブ構成で `bin/budget-check` を実行する。
`budget-measure` ジョブは `persist-credentials: false` でチェックアウトし、トークンを持たない環境で `.dotfiles/bin/budget-check --measure-to` を実行して `docs/budgets.md` の全予算（`scripts/test-skip-budget.sh` を含む）を計測し、結果を artifact として渡す。
`budget-report` ジョブは対象リポジトリをチェックアウトせず、`issues: write` 権限で `.dotfiles/bin/budget-check --report-from` を実行して予算違反 issue を記録する。

### 対象と境界の明確化

ソースアーカイブ（`cabal sdist`）を対象とする `sdist` ジョブは、リポジトリルートの `docs/` や `conformance/data/` がアーカイブに含まれない構造上、`skippedWithout` によるスキップが意図的に発生する。
そのため、`sdist` ジョブにおけるソースアーカイブ外ファイル不在によるスキップは、本予算の集計対象外とする。
同様に、`conformance-languages` ジョブにおける未実装言語のジョブ単位スキップも、本予算の対象外とする。

## 実装しないこと

- `sdist` ジョブのソースアーカイブ内テストを本予算の対象に含めること。
- `scripts/test-entry-parity.sh` における未対応文法の情報出力（`skip ADR 0137 I1: ...`）を本予算の `# SKIP` 集計に含めること。
- [ADR 0102](0102-judge-performance-budgets-in-ci.md) で定めた 16 ms の言語サーバー応答時間予算の指標や値を変更すること。

## 不変条件

- `I1`: スキップ集計関数に任意のテスト出力テキストを渡したとき、行頭または空白の後に `skipped:` を持つ行の数と、`# SKIP` を含む TAP テスト行の数の和である 0 以上の整数を返し、両者が混在する場合も漏れなく合算する。
- `I2`: `scripts/test-skip-budget.sh` は、全テストスイートが成功したときにスキップ合計件数（0 以上の整数）のみを標準出力の最終行に出力して終了コード 0 で終了し、テストコマンドが失敗したときは数を出力せず 0 以外の終了コードで終了する。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| Tasty 出力に `skipped:` 行が 0 件、Node TAP 出力に `# SKIP` 行が 0 件 | 合計 `0` を返す | I1 |
| Tasty 出力に `  skipped: ../../.git is not in a source archive` が 1 件、Node TAP 出力に `# SKIP` 行が 0 件 | 合計 `1` を返す | I1 |
| Tasty 出力に `skipped:` 行が 0 件、Node TAP 出力に `ok 1 - case # SKIP LIBPEGHS and PEG_HS are not set` が 1 件 | 合計 `1` を返す | I1 |
| Tasty 出力に `skipped:` 行が 2 件、Node TAP 出力に `# SKIP` 行が 3 件 | 合計 `5` を返す | I1 |
| テスト名やログ本文に `skipped` を含むが `skipped:` にも `# SKIP` にも一致しない行のみ | 合計 `0` を返す | I1 |
| 全テストスイートが成功しスキップ合計が 0 件の状態で `scripts/test-skip-budget.sh` を実行 | 最終行が `0`、終了コード 0 | I2 |
| テストスイートの一部が失敗する状態で `scripts/test-skip-budget.sh` を実行 | 最終行に数を出さず、終了コード非 0 | I2 |

## 受けいれ条件

- `A1`: `docs/budgets.md` に本 ADR の「予算の一覧への追加」で定めた行が存在し、リポジトリのルートで `scripts/test-skip-budget.sh` を実行するとスキップ合計件数 `0` が標準出力の最終行に出力される。
- `A2`: `.github/workflows/ci.yml` の `test`、`peghs`、`editors` ジョブでスキップが 1 件以上発生したときにジョブが失敗する。
- `A3`: `main` ブランチへの `push` 時に `budget-measure` と `budget-report` ジョブが `bin/budget-check` を用いて `docs/budgets.md` の予算を計測して結果を判定する。

## テスト設計

`I1` は `scripts/test-skip-budget.test.mjs` に `node:test` で単体テストを書き、境界入力表の 5 ケース（0 件、Tasty 1 件、Node 1 件、混在 5 件、非一致行のみ）を検証する。
テスト名は `ADR 0151 I1: ...` の形式にする。

`I2` は `scripts/test-skip-budget.test.mjs` から偽のテストコマンド（`PATH` 先頭に配置したスタブ）を用いて `scripts/test-skip-budget.sh` を実行し、成功時の最終行出力と失敗時の終了コードを検証する。
テスト名は `ADR 0151 I2: ...` の形式にする。

`A1`、`A2`、`A3` は本 ADR を実装するプルリクエストおよび `main` へのマージ後の GitHub Actions 実行ログで確認する。
`scripts/test-skip-budget.test.mjs` は `.github/workflows/ci.yml` の `changes` ジョブで他の予算テストとあわせて実行する。

## トレードオフ

`scripts/test-skip-budget.sh` は単一プロセス内で Haskell と Node.js の全テストスイートをビルドして実行するため、単体実行では数分から十数分の時間を要する。
一方、プルリクエストの CI では既存の `test`、`peghs`、`editors` ジョブが並列に実行されており、各ジョブのログでスキップ 0 件を検証することで待ち時間の増加を抑えられる。
また、`testCaseInfo` の出力文言や TAP 形式の `# SKIP` に依存するため、将来テストランナーの出力形式が変わった場合は集計パターンの更新が必要になる。

## 参考文献

- [ADR 0046](0046-docs-cli-and-ci-before-v0-1-0.md)：ソースアーカイブ外ファイルのテストを `skippedWithout` とした経緯
- [ADR 0101](0101-run-ci-for-documents-that-tests-read.md)：テストとビルドが読む文書の入力の一覧
- [ADR 0102](0102-judge-performance-budgets-in-ci.md)：性能の予算を CI の計測で判定する方針と `docs/budgets.md` の形式
- [ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md)：言語ごとの適合性テストと `scripts/conformance-languages.test.mjs`
