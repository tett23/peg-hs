# ADR 0109: Lean の証明の検査を夜間に動かす

Status: superseded [{"part":"証明を変えるプルリクエスト","by":["docs/adr/0148-move-all-lean-proof-checks-to-nightly.md"],"kind":"replace"}]

## 文脈

[ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md) は、Lean の証明を CI で検査すると決めた。
テスト設計の節は、メタ文法、生成器、検査器、翻訳器、証明、ツールチェーンのいずれかが変われば再検査するとしている。
今の `.github/workflows/ci.yml` は、この検査を `haskell` のジョブのステップ `Check Lean proofs and compare the Haskell entry points` (`verification/check.sh`) で、コードを変えるすべてのプルリクエストと main への push で動かす。

このステップが、CI の待ち時間のほとんどを占めている。
証明を足すたびに検査は長くなり、Haskell だけを変えるプルリクエストも、マージまで 1 時間半から 2 時間待つ。
自動マージ ([ADR 0072](0072-required-checks-for-auto-merge.md)) は `ci` のジョブを待つので、ほかのジョブが数分で終わっても、マージはこのステップが終わるまで進まない。

この ADR は、証明の検査をプルリクエストの CI から外し、毎晩の検査に移す。
証明のファイルを変えるプルリクエストと、リリースでは、これまでどおり検査する。

## 調査した事項

main の成功した CI の三回分で、`haskell` のジョブのステップごとの時間を `gh api repos/tett23/peg-hs/actions/runs/<ID>/jobs` で取った (2026-12-08 の実行)。
時間は、各ステップの `started_at` と `completed_at` の差である。

| 実行の ID | `Build` | `Install elan for the Lean proofs` | `Install the parser generator and fetch the GHC grammar ...` | `Check Lean proofs and compare the Haskell entry points` |
| --- | --- | --- | --- | --- |
| 48058412058 | 30 秒 | 0 秒 | 3 秒 | 5107 秒 |
| 48039887097 | 46 秒 | 1 秒 | 2 秒 | 5668 秒 |
| 48039824689 | 43 秒 | 1 秒 | 3 秒 | 6508 秒 |

同じ API で取ったジョブの時間は、次のとおりである。

- 実行 48039887097 では、`haskell` は 12:19:37 から 13:46:03 まで (86 分 26 秒) 動いた。
- 同じ実行で、ほかのジョブで最も長かったのは `sdist-3` の 12:19:37 から 12:27:59 まで (8 分 22 秒) だった。
- `ci` のジョブは、`haskell` が終わった 13:46:06 に始まった。

`verification/check.sh` は、Lean のモジュールを `lean` で検査するほかに、次のものを読む。

- `packages/peg-grammar/src/Peg/Grammar.hs`、`packages/peg-grammar/src/Peg/Grammar/Assemble.hs`、`packages/peg-runtime/src/Peg/Runtime/Position.hs` などの Haskell のソース。`runghc` の抽出器と、`check-translate-*.sh` の翻訳で読む。
- `packages/peg-grammar/grammar/Peg.hpeg`、`packages/peg-grammar/grammar/PegSyntax.hpeg`、`packages/peg-codegen/test/fixtures/Templates.hpeg`。
- `cabal exec` で動かす peg-grammar、peg-codegen、peg-runtime のビルドと、`peg-hs` の実行ファイル (`verification/check.sh` の `Boundary.hs` と `list-bin exe:peg-hs` の行)。
- `scripts/regen-fixtures.sh` (`verification/check-ghc-parser-trace.sh` が動かす)。

このため、Haskell のソースだけを変えたプルリクエストでも、翻訳や抽出の結果が変わって検査が落ちることがある。

`.github/workflows/lsp-latency.yml` の `notify` のジョブは、`scripts/lsp-median-issue.mjs` で、本文の印 (`issueMarker`) を持つ issue を探し、開いた issue があればそれを更新し、無ければ作る ([ADR 0099](0099-open-an-issue-for-lsp-median-latency.md))。
印は、本文に含まれるかで探す (`issue.body.includes(issueMarker)`)。
このジョブだけが `issues: write` を持ち、計測のジョブは `contents: read` だけを持つ。

`.github/workflows/release.yml` は、タグの push で動き、`check` のジョブの後にパッケージと実行ファイルを作り、`needs: [check, packages, executable, editors, wasm]` のジョブ `release` で Release を作る。
証明は検査していない。

`verification/README.md` の「CI での動き方」の節は、`ci.yml` の `haskell` のジョブが check.sh を動かすこと、この README だけの変更では check.sh が動かないこと、メタ文法、生成器、検査器、翻訳器、証明、ツールチェーンのどれかを変えると check.sh が動くことを書いている。

## 実装すること

### 証明の検査のワークフロー

`.github/workflows/proofs.yml` を足す。
`workflow_call` だけで動く再利用のワークフローで、ジョブ `proofs` を一つ持つ。

- `proofs` は、今の `haskell` のジョブと同じ手順で GHC と cabal を用意し、`cabal build all` を動かす。キャッシュのキーも `haskell` と同じにする。
- 呼ぶ側のワークフローの `env` は呼ばれるワークフローに渡らないので、`proofs.yml` は `ci.yml` と同じ `GHC_VERSION`、`CABAL_VERSION`、`GHCUP_INSTALL_BASE_PREFIX` を自分の `env` に持つ。GHC の版を変えるときは、`ci.yml`、`release.yml`、`proofs.yml` を同じコミットで変える。
- その後に、今の `haskell` の三つのステップ (`Install elan for the Lean proofs`、`Install the parser generator and fetch the GHC grammar for derivation checks`、`Check Lean proofs and compare the Haskell entry points`) を、中身を変えずに移す。
- 権限は `contents: read` だけとする。

`ci.yml` の `haskell` のジョブからは、この三つのステップを消す。
`haskell` には、ビルド、`peg-hs fmt --check`、`peg-hs lint`、版の確かめ、`cabal check` が残る。

### 夜間の検査

`.github/workflows/nightly-proofs.yml` を足す。

- `schedule` の `cron: '0 18 * * *'` (毎日 18:00 UTC、日本時間の 3:00) と、`workflow_dispatch` で動く。どちらも既定のブランチ (main) の先端を検査する。
- ジョブ `proofs` は `uses: ./.github/workflows/proofs.yml` で検査を呼ぶ。
- ジョブ `notify` は `needs: proofs` と `if: always() && github.event_name == 'schedule'` を持ち、`proofs` の結果で issue を更新する。権限は `contents: read` と `issues: write` とする。
- `concurrency` の group を `nightly-proofs` とし、`cancel-in-progress: false` とする。動いている実行は取り消さない。待ちの実行は一つだけ残り、さらに来た実行が待ちの実行に代わる。

検査と issue の書き込みを別のワークフローに分けるのは、`proofs.yml` を呼ぶ `ci.yml` と `release.yml` に `issues: write` を渡さないためである。

### 夜間の失敗の issue

`notify` は `scripts/proofs-issue.mjs` を動かす。
このスクリプトは、本文に印 `<!-- peg-hs-nightly-proofs -->` を含む開いた issue を探し、`proofs` の結果と合わせて次のどれか一つを行う。
決め方は純粋な関数 `decide(result, hasOpenIssue)` に置き、GitHub の API を呼ぶ部分と分ける。

| `proofs` の結果 | 印を持つ開いた issue | 行うこと |
| --- | --- | --- |
| `failure` か `cancelled` | 無い | 題 `Nightly Lean proofs fail on main` の issue を作る。本文は印、検査したコミット、実行の URL |
| `failure` か `cancelled` | ある | その issue に、検査したコミットと実行の URL をコメントする |
| `success` | ある | 通ったコミットと実行の URL をコメントし、issue を閉じる |
| `success` | 無い | 何もしない |
| `skipped` | どちらでも | 何もしない |

`scripts/proofs-issue.test.mjs` に `decide` のテストを置き、`ci.yml` の `changes` のジョブの `Test LSP median monitoring and the budgets` のステップで、ほかの issue のテストと一緒に動かす。
ステップの名前は `Test the issue scripts and the budgets` に変える。

### 証明を変えるプルリクエスト

`scripts/ci-changes.mjs` に `needsProofs(paths)` を足す。
`needsProofs` は、`verification/` で始まり文書でない (`isDocument` が偽の) パスか、`.github/workflows/proofs.yml` が一つでもあれば真を返す。
`verification/README.md` などの文書は check.sh が読まないので、それだけの変更では検査しない。
`proofs.yml` は検査の手順 (elan、Happy、GHC の文法の取得先) を持つので、それを変える変更では検査する。

`scripts/ci-changes.mjs` のコマンドは、`--proofs` を最初の引数に付けると、`needsBuild` の代わりに `needsProofs` の結果を `true` か `false` で出す。
付けないときの振る舞いは変えない。

`ci.yml` の `changes` のジョブは、プルリクエストのときだけ、`node scripts/ci-changes.mjs --proofs <merge-base> <head>` で `needsProofs` を求め、`outputs` の `proofs` に書く。
main への push では `proofs` を偽とする。
プルリクエストで通った検査を、マージの後にもう一度動かさないためである。

`ci.yml` にジョブ `proofs` を足す。
`needs: changes`、`if: needs.changes.outputs.proofs == 'true'` を持ち、`uses: ./.github/workflows/proofs.yml` で検査を呼ぶ。
`ci` のジョブの `needs` に `proofs` を足す。
飛ばした `proofs` は `skipped` なので、`ci` は今の判定のまま通る。

### リリース

`release.yml` にジョブ `proofs` を足す。
`needs: check` を持ち、`uses: ./.github/workflows/proofs.yml` でタグのコミットを検査する。
ジョブ `release` の `needs` に `proofs` を足す。
証明が通らないタグからは Release を作らない。

### 文書

`CONTRIBUTING.md` と `CONTRIBUTING.ja.md` の「CI jobs」の節を直す。

- ワークフローの数を六つにし、`proofs.yml` が `ci.yml`、`release.yml`、`nightly-proofs.yml` から呼ばれる再利用のワークフローであることを書く。
- `haskell` の説明はそのままとする (今の説明も証明の検査を書いていない)。
- `proofs` のジョブ (`needsProofs` が真のプルリクエストだけで動く) を足す。
- `nightly-proofs.yml` の段落 (時刻、issue の扱い、マージを止めないこと) を足す。
- 「Release procedure」に、Release の前に証明を検査することを足す。

`verification/README.md` の「CI での動き方」の節を、`proofs.yml`、プルリクエストでの条件 (`needsProofs`)、夜間の検査、リリースでの検査に合わせて書き直す。

### 置き換える ADR のステータス

この ADR を採択するコミットで、[ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md) のステータスを `superseded-pending [{"part":"テスト設計（再検査の時機）","by":["docs/adr/0109-run-the-lean-proofs-nightly.md"],"kind":"replace"}]` にする。
置き換えるのは、テスト設計の節の「メタ文法、生成器、検査器、翻訳器、証明、ツールチェーンのいずれかが変われば再検査する」の時機である。
検査の中身 (`lean --version` の一致、定理のカーネルでの検査、公理の列挙) は変えない。

## 実装しないこと

- `verification/check.sh` の中身と、検査する定理は変えない。
- 検査を速くすること (Lean のビルドのキャッシュ、並列化) はこの ADR では行わない。
- main の先端が前の夜から変わっていなくても、夜間の検査を飛ばさない。前の実行を探す手順を持たないためである。
- Haskell のソースや文法を変えるプルリクエストで、`verification/` を変えていなくても証明を検査する判定 (`check.sh` が読むパスの一覧) は持たない。その一覧は証明を足すたびに変わり、保守の手間が速さの得を上回るためである。
- `workflow_dispatch` と、プルリクエストとリリースでの失敗では、issue を作らない。その場で実行を見る人がいるためである。
- ブランチ保護の必須のチェックは変えない (`adr` と `ci` のまま)。

## 不変条件

- I1: 任意のパスの列 `paths` について、`needsProofs(paths)` が真であることと、`paths` のどれかが「`verification/` で始まり `isDocument` が偽」か「`.github/workflows/proofs.yml` と等しい」ことは同値である。
- I2: 任意の結果 `result` (`success`、`failure`、`cancelled`、`skipped`) と `hasOpenIssue` について、`decide(result, hasOpenIssue)` は「実装すること」の表の行のとおり、`create`、`comment`、`close`、`none` のどれか一つを返す。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| `needsProofs([])` | 偽 | I1 |
| `needsProofs(['verification/check.sh'])` | 真 | I1 |
| `needsProofs(['packages/peg-grammar/src/Peg/Grammar.hs', 'verification/Guard.lean'])` | 真 | I1 |
| `needsProofs(['verificationx/a.lean'])` | 偽 | I1 |
| `needsProofs(['docs/verification/a.md'])` | 偽 | I1 |
| `needsProofs(['verification'])` | 偽 | I1 |
| `needsProofs(['verification/README.md'])` | 偽 | I1 |
| `needsProofs(['.github/workflows/proofs.yml'])` | 真 | I1 |
| `needsProofs(['.github/workflows/ci.yml'])` | 偽 | I1 |
| `decide('failure', false)` | `create` | I2 |
| `decide('cancelled', true)` | `comment` | I2 |
| `decide('success', true)` | `close` | I2 |
| `decide('success', false)` | `none` | I2 |
| `decide('skipped', true)` | `none` | I2 |

## 受けいれ条件

- A1: `ci.yml` に `verification/check.sh` を動かすステップが無く、`elan` と `happy` を入れるステップも無い。
- A2: `verification/` を変えないプルリクエストで、`ci.yml` の `proofs` のジョブが `skipped` になり、`ci` が通る。
- A3: `verification/` を変えるプルリクエストで、`ci.yml` の `proofs` のジョブが `verification/check.sh` を動かし、`ci` がその結果に従う。
- A4: マージの後、main で `nightly-proofs.yml` を `workflow_dispatch` で動かし、`proofs` が通る。
- A5: `release.yml` のジョブ `release` の `needs` に `proofs` があり、`proofs` が `proofs.yml` を呼ぶ。

## テスト設計

I1 と I2 は、実装の前に Node のテストを書いて落ちることを確かめる。

- I1 は `scripts/ci-changes.test.mjs` に、境界の表の `needsProofs` の行を一つずつテストにする。`--proofs` を付けたコマンドの出力も、既存のコマンドのテストと同じ形で確かめる。テストの名前は `ADR 0109 I1: ` で始める。
- I2 は `scripts/proofs-issue.test.mjs` に、`decide` の四つの結果と二つの `hasOpenIssue` の組 (八通り) をすべてテストにする。テストの名前は `ADR 0109 I2: ` で始める。

受けいれ条件は、次の手順で確かめる。

- A1: `grep -nE '^[[:space:]]*(run|- name|- run):.*(check\.sh|elan|happy)' .github/workflows/ci.yml` が何も出さないことを確かめる。
- A2: この ADR の実装のプルリクエストは、`verification/` では文書の `verification/README.md` だけを変え、`proofs.yml` を足す。`proofs.yml` を足すので、そのプルリクエストでは `proofs` が動く。マージの後、`needsProofs` が偽の最初のプルリクエストで、`proofs` が `skipped` になり、`ci` が通ることを `gh pr checks` で確かめる。
- A3: マージの後、`verification/` を変える最初のプルリクエストで、`proofs` のジョブのログに `verification/check.sh` の実行があり、`ci` がその結果を待つことを確かめる。
- A4: マージの後、`gh workflow run nightly-proofs.yml --ref main` で動かし、`gh run watch` で `proofs` が通ることを確かめる。`notify` は `workflow_dispatch` では `skipped` になることも確かめる。
- A5: `release.yml` を読み、ジョブ `release` の `needs` に `proofs` があることを確かめる。次のリリースのタグで、`proofs` が動いてから Release が作られることを確かめる。

## トレードオフ

Haskell のソースや文法を変えて証明を壊す変更も、マージは止まらない。
壊れたことは、その夜の検査で issue になるまで分からず、壊れた main の上に次のプルリクエストがマージされることがある。
壊れた原因のコミットは、前の夜に通ったコミットとの間にあるので、`git log` で範囲を絞れる。
リリースでは検査するので、証明が通らない版を Release にすることは無い。

リリースは、証明の検査の分 (今は 1 時間半から 2 時間) だけ長くなる。
タグの後に証明の失敗が分かると、直してタグを打ち直す必要がある。
夜間の検査が通っているコミットにタグを打てば、この手戻りは避けられる。

公開リポジトリでは、60 日のあいだ活動が無いと `schedule` のワークフローが止まる (GitHub Actions の仕様。このリポジトリでは確かめていない)。
止まっても、リリースでは検査するので、証明が通らない版を Release にすることは無い。

`verification/` を変えるプルリクエストは、これまでどおり検査を待つ。
証明の作業は、検査が通らないとマージしても意味が無いので、待つのは妥当である。

## 参考文献

- [ADR 0097: Lean で hpeg の構文解析と生成した Haskell の構文を検証する](0097-verify-hpeg-and-generated-haskell-in-lean.md)
- [ADR 0072: 自動マージのために、必須のチェックを一つにまとめる](0072-required-checks-for-auto-merge.md)
- [ADR 0099: 編集応答時間の中央値が 16 ms を超えたら CI から issue を立てる](0099-open-an-issue-for-lsp-median-latency.md)
- [ADR 0101: テストとビルドが読む文書の変更では CI を省かない](0101-run-ci-for-documents-that-tests-read.md)
- [GitHub Actions: Events that trigger workflows (`schedule`)](https://docs.github.com/en/actions/writing-workflows/choosing-when-your-workflow-runs/events-that-trigger-workflows#schedule)
- [GitHub Actions: Reusing workflows](https://docs.github.com/en/actions/sharing-automations/reusing-workflows)
