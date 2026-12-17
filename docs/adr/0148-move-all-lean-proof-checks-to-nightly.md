# ADR 0148: Lean の証明の検査をプルリクエストの CI から外し夜間検査へ統一する

Status: accepted-pending

## 文脈

[ADR 0109](0109-run-the-lean-proofs-nightly.md) は、コードや文法だけを変えるプルリクエストから Lean の証明の検査を外し、夜間の定期検査へ移した。
しかし、`verification/` の下の文書でないファイルか `.github/workflows/proofs.yml` を変えるプルリクエストでは、引き続き `.github/workflows/ci.yml` の `proofs` ジョブが必須ゲートとして動く。

この `proofs` ジョブの待ち時間が、証明を更新する開発の速度を著しく阻害している。
実際に PR #209、#211、#220、#227、#229 では、プルリクエストごとに `proofs` ジョブの完了まで 2 時間から 3 時間のブロックが発生した。
また、`ci` ジョブの `needs` に `proofs` が含まれるため、他のテストが数分で終わっても自動マージが進まない。

この ADR は、プルリクエストの CI から `proofs` の必須ゲートを完全に外す。
以後は夜間の定期検査（`.github/workflows/nightly-proofs.yml`）による `main` の検査と失敗時の issue 通知、およびリリースと手動実行での検査へ統一する。

## 調査した事項

現在のリポジトリの CI 設定とスクリプトを読み、次の事実を確かめた。

- `.github/workflows/ci.yml`（40-79 行目）の `changes` ジョブは、プルリクエスト時に `node scripts/ci-changes.mjs --proofs` を呼び出して `outputs.proofs` を出力し、main への push 時は `proofs=false` を出力する。
- `.github/workflows/ci.yml`（1027-1030 行目）の `proofs` ジョブは `needs.changes.outputs.proofs == 'true'` のとき `.github/workflows/proofs.yml` を呼び出し、`ci` ジョブ（1036-1037 行目）は `needs` に `proofs` を持つ。
- `scripts/ci-changes.mjs`（34-38、58 行目）は `needsProofs(paths)` と `--proofs` モードを持ち、`scripts/ci-changes.test.mjs`（121-205 行目）は `ADR 0109 I1` と `ADR 0110 I2` のテストを持つ。
- `.github/workflows/nightly-proofs.yml` は毎日 18:00 UTC（日本時間 3:00）の `schedule` と `workflow_dispatch` で `.github/workflows/proofs.yml` を呼び、`schedule` 実行時のみ `notify` ジョブが `scripts/proofs-issue.mjs` を動かして失敗時の issue 作成またはコメント、成功時の issue クローズを行う。直近の成功実行（49933474840、49751398049）はそれぞれ約 101 分と約 107 分を要した。
- `.github/workflows/release.yml`（230-235 行目）は `proofs` ジョブで `.github/workflows/proofs.yml` を呼び、`release` ジョブの `needs` に `proofs` を持つ。
- `verification/README.md`（1145-1161 行目）、`CONTRIBUTING.md`（261、297、310-315 行目）、`CONTRIBUTING.ja.md`（262、298、311-316 行目）は、プルリクエストの `ci.yml` が `needsProofs` に基づいて `proofs` ジョブを動かす前提で書かれている。

## 実装すること

### プルリクエスト CI からの `proofs` ゲート削除

`.github/workflows/ci.yml` から `proofs` ジョブ（1025-1030 行目）を削除し、`ci` ジョブの `needs`（1037 行目）から `proofs` を除く。
あわせて `changes` ジョブの `outputs.proofs`（44 行目）と、`diff` ステップ内の `scripts/ci-changes.mjs --proofs` 呼び出し、および `proofs=false` と `proofs=$proofs` の行（70、74、78 行目）を削除し、関連コメント（36-39、1032-1035 行目）を更新する。

`scripts/ci-changes.mjs` から `needsProofs` 関数と `--proofs` モードを削除し、`modes` には `--languages` だけを残す。
`Usage` 文字列も `Usage: node scripts/ci-changes.mjs [--languages] <before> <after>` に更新する。

### 夜間検査とリリース検査の維持

`.github/workflows/nightly-proofs.yml` と `scripts/proofs-issue.mjs` による夜間検査（毎日 18:00 UTC）および `workflow_dispatch` による手動実行はそのまま維持する。
定時実行が `failure` または `cancelled` で終わった場合の issue 作成（題 `Nightly Lean proofs fail on main`、印 `<!-- peg-hs-nightly-proofs -->`）またはコメント追記、および `success` 時の issue クローズも変えない。

`.github/workflows/release.yml` の `proofs` ジョブと `release` ジョブの `needs` における `proofs` 依存もそのまま維持し、証明が通らないタグからは Release を作らない方針を保つ。
`.github/workflows/nightly-proofs.yml`（4-5 行目）と `.github/workflows/proofs.yml`（4-5 行目）のコメントからは、プルリクエストの CI で `proofs.yml` を呼ぶ旨の記述を除く。

### 文書と既存 ADR のステータス更新

`verification/README.md` の「CI での動き方」の節、`CONTRIBUTING.md` の「CI jobs」の節、および `CONTRIBUTING.ja.md` の「CI jobs」の節を更新する。
これらの文書からプルリクエスト時の `proofs` ジョブと `needsProofs` の記述を除き、証明の検査が夜間検査（`nightly-proofs.yml`）、リリース（`release.yml`）、および手動実行のみで動くことを明記する。

この ADR を採択するコミットで、[ADR 0109](0109-run-the-lean-proofs-nightly.md) のステータスを `superseded [{"part":"証明を変えるプルリクエスト","by":["docs/adr/0148-move-all-lean-proof-checks-to-nightly.md"],"kind":"replace"}]` に更新する。
あわせて、`--proofs` 呼び出しの廃止に伴い [ADR 0110](0110-count-the-proofs-decision-apart-from-adr-0101.md) のステータスを `superseded [{"part":"--proofs の扱い（I1、I2）","by":["docs/adr/0148-move-all-lean-proof-checks-to-nightly.md"],"kind":"replace"}]` に更新する。

## 実装しないこと

- `verification/check.sh` の中身や、検査する定理および局所検査スクリプトは変えない。
- 夜間検査の実行時刻、頻度、`scripts/proofs-issue.mjs` の `decide` 関数の振る舞いは変えない。
- `.github/workflows/release.yml` におけるタグリリース時の証明検査は外さない。
- Lean のビルドのキャッシュや並列化による検査の高速化は、この ADR では行わない。

## 不変条件

- I1: `.github/workflows/ci.yml` に `proofs` ジョブが無く、`ci` ジョブの `needs` に `proofs` が無く、`changes` ジョブに `outputs.proofs` および `scripts/ci-changes.mjs --proofs` の呼び出しが無い。
- I2: `scripts/ci-changes.mjs` は `--proofs` を受け付けず、先頭引数に `--proofs` を渡して実行すると 0 でない終了コードで終わり、標準出力に何も書かない。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 現在の `.github/workflows/ci.yml` | `proofs` ジョブ無し、`ci.needs` に `proofs` 無し、`--proofs` 呼び出し無し | I1 |
| `node scripts/ci-changes.mjs --proofs HEAD HEAD` | 0 でない終了コード、標準出力は空 | I2 |
| `node scripts/ci-changes.mjs --proofs` | 0 でない終了コード、標準出力は空 | I2 |
| `node scripts/ci-changes.mjs --languages HEAD HEAD` | 終了コード 0、`false` を出力 | I2 |

## 受けいれ条件

- A1: `verification/` 配下の文書でないファイルまたは `.github/workflows/proofs.yml` を変更するプルリクエストで、`.github/workflows/ci.yml` が `proofs` ジョブを実行せず、`ci` ジョブが通る。
- A2: `scripts/ci-changes.mjs` に `needsProofs` の定義が無く、`node --test scripts/ci-changes.test.mjs scripts/proofs-issue.test.mjs` がすべて通る。
- A3: `.github/workflows/nightly-proofs.yml`（夜間実行および `workflow_dispatch`）と `.github/workflows/release.yml` の `proofs` ジョブが引き続き `.github/workflows/proofs.yml` を呼び出し、`verification/README.md`、`CONTRIBUTING.md`、`CONTRIBUTING.ja.md` の記述と一致する。

## テスト設計

I1 と I2 は、実装の前に `scripts/ci-changes.test.mjs` を更新して落ちることを確かめる。

- `scripts/ci-changes.test.mjs` から `needsProofs` のインポートと `ADR 0109 I1` のテストを削除する。
- `changesCalls` と `ADR 0110 I2, ADR 0114 I8` のテストを更新し、`ci.yml` に `proofs` ジョブと `ci.needs` の `proofs` と `changes` の `outputs.proofs` と `--proofs` 呼び出しが無いことを確かめるテストを `ADR 0148 I1, ADR 0114 I8: ` で始まる名前で書く。
- `--proofs` を渡したときに非ゼロで終了し標準出力が空であることを確かめるテストを `ADR 0148 I2: ` で始まる名前で書く。
- `scripts/proofs-issue.test.mjs` の `ADR 0109 I2` のテストはそのまま残し、夜間検査の issue 判定を引き続き保証する。

受けいれ条件は、次の手順で確かめる。

- A1: 実装のプルリクエスト（`verification/README.md` とワークフローを変更）またはその後の `verification/` を変更する最初のプルリクエストで、`gh pr checks` に `proofs` ジョブが現れず `ci` が通ることを確かめる。
- A2: `grep -n 'needsProofs' scripts/ci-changes.mjs` が何も出力せず、`node --test scripts/ci-changes.test.mjs scripts/proofs-issue.test.mjs` が終了コード 0 で終わることを確かめる。
- A3: マージ後に `gh workflow run nightly-proofs.yml --ref main` で手動実行して `proofs` が通ることを確かめ、`release.yml` の `release.needs` に `proofs` があることと各文書の記述を目視で確かめる。

## トレードオフ

`verification/` を変更するプルリクエストがマージ前に `verification/check.sh` の全体を通さなくなるため、証明や翻訳を壊す変更が `main` にマージされる可能性がある。
しかし、毎晩 18:00 UTC の `nightly-proofs.yml` が `main` の先端を検査して失敗時に issue を立てるため、破損は翌日には検知できる。

プルリクエストで 2 時間から 3 時間のブロックが無くなることで、証明の修正や翻訳器の更新を含むプルリクエストも他の変更と同じ速度でマージできる。
変更の安全性をマージ前に確かめたい場合は、手元で `verification/check.sh` や対象の部分スクリプトを動かすか、ブランチまたはマージ後に `workflow_dispatch` で確認する運用で補える。

## 参考文献

- [ADR 0109: Lean の証明の検査を夜間に動かす](0109-run-the-lean-proofs-nightly.md)
- [ADR 0110: 証明の要否の判定を ADR 0101 の不変条件から分けて数える](0110-count-the-proofs-decision-apart-from-adr-0101.md)
- [ADR 0114: 言語の適合性テストを CI に足す](0114-add-the-conformance-tests-of-the-languages-to-ci.md)
