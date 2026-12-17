# ADR 0110: 証明の要否の判定を [ADR 0101](0101-run-ci-for-documents-that-tests-read.md) の不変条件から分けて数える

Status: superseded [{"part":"--proofs の扱い（I1、I2）","by":["docs/adr/0148-move-all-lean-proof-checks-to-nightly.md"],"kind":"replace"}]

## 文脈

[ADR 0109](0109-run-the-lean-proofs-nightly.md) は、`scripts/ci-changes.mjs` に `--proofs` を足した。
最初の引数が `--proofs` のとき、コマンドは `needsBuild` の代わりに `needsProofs` の結果を出す。
[ADR 0109](0109-run-the-lean-proofs-nightly.md) は、`ci.yml` の `changes` のジョブで、プルリクエストのときだけこの形を呼ぶとも決めた。

この二つは、[ADR 0101](0101-run-ci-for-documents-that-tests-read.md) の不変条件の二つと、文面の上で食い違う。

- [ADR 0101](0101-run-ci-for-documents-that-tests-read.md) の I2 は、「引数がちょうど二つでないとき」は 0 でない終了コードで終わるとする。`--proofs` の形は引数が三つあり、正しく動く。
- [ADR 0101](0101-run-ci-for-documents-that-tests-read.md) の I4 は、`changes` のジョブに `scripts/ci-changes.mjs` の呼び出しが「ちょうど二つ（プルリクエストと push）」あるとする。[ADR 0109](0109-run-the-lean-proofs-nightly.md) の後は、`--proofs` の呼び出しを足して三つになる。

[ADR 0109](0109-run-the-lean-proofs-nightly.md) はこの食い違いを書いておらず、[ADR 0101](0101-run-ci-for-documents-that-tests-read.md) を変える記録も持たない。
この ADR は、二つの不変条件を、`--proofs` の形と分けて書き直す。
ビルドとテストの要否の判定 (`needsBuild`) の振る舞いは変えない。

## 調査した事項

[ADR 0109](0109-run-the-lean-proofs-nightly.md) の実装のプルリクエスト (#179、ブランチ `adr-0109-impl`) を読んで、次のことを確かめた。

- `scripts/ci-changes.mjs` は、`process.argv[2] === '--proofs'` のとき `needsProofs` を使い、残りの引数を `process.argv.slice(3)` で取る。そうでなければ `needsBuild` を使い、`process.argv.slice(2)` で取る。どちらも、取った引数が二つでないか空のものがあれば、使い方を標準エラーに書いて終了コード 1 で終わる。
- `ci.yml` の `changes` のジョブの `diff` の段は、プルリクエストで `node scripts/ci-changes.mjs "$(git merge-base "$BASE" "$HEAD")" "$HEAD"` と `node scripts/ci-changes.mjs --proofs "$(git merge-base "$BASE" "$HEAD")" "$HEAD"` を、push で `node scripts/ci-changes.mjs "$BEFORE" "$GITHUB_SHA"` を呼ぶ。push では `proofs=false` とする。
- `scripts/ci-changes.test.mjs` の `ADR 0101 I4: ...` のテストは、`--proofs` の付かない呼び出しだけを正規表現 `scripts\/ci-changes\.mjs(?! --proofs)` で数え、二つであることを確かめるように変えてある。

## 実装すること

### 不変条件の書き直し

[ADR 0101](0101-run-ci-for-documents-that-tests-read.md) の I2 と I4 を、この ADR の I1 と I2 で置き換える。
置き換えた後の中身は「不変条件」の節に書く。
[ADR 0101](0101-run-ci-for-documents-that-tests-read.md) の I1 と I3 は変えない。

### テストの名前

[ADR 0101](0101-run-ci-for-documents-that-tests-read.md) I2 と I4 を確かめる `scripts/ci-changes.test.mjs` のテストの名前を、`ADR 0110 I1: ` と `ADR 0110 I2: ` で始まる名前に付け直す。
`--proofs` の形で引数が誤っているときのテスト (いまの名前は `ADR 0109 I1: --proofs with wrong arguments fails and prints nothing`) は、この ADR の I1 も確かめるので、`ADR 0109 I1, ADR 0110 I1: ` で始まる名前にする。

### ステータス

この ADR を採択するコミットで、[ADR 0101](0101-run-ci-for-documents-that-tests-read.md) のステータスを `superseded [{"part":"不変条件（I2、I4）","by":["docs/adr/0110-count-the-proofs-decision-apart-from-adr-0101.md"],"kind":"replace"}]` にする。

実装は、[ADR 0109](0109-run-the-lean-proofs-nightly.md) の実装のプルリクエスト (#179) に足す。
二つの ADR の実装は同じファイルを変え、別々にマージすると、どちらかのマージの時点で不変条件のテストが ADR と合わなくなるためである。

## 実装しないこと

- `scripts/ci-changes.mjs` と `ci.yml` の振る舞いは、#179 のものから変えない。
- `needsBuild`、`needsProofs`、[ADR 0101](0101-run-ci-for-documents-that-tests-read.md) の I1 と I3、[ADR 0109](0109-run-the-lean-proofs-nightly.md) の I1 と I2 は変えない。

## 不変条件

- I1: `scripts/ci-changes.mjs` の引数から、先頭の `--proofs` を一つ (あれば) 除いたものを、残りの引数とする。前のコミットが `0` をちょうど 40 個並べた文字列のとき、コマンドは `git` を動かさずに `true` を出す。残りの引数がちょうど二つでないとき、どちらかが空のとき、`git diff` が失敗したときは、0 でない終了コードで終わり、標準出力に何も出さない。
- I2: `.github/workflows/ci.yml` に `paths-ignore` が無い。`changes` のジョブには、`--proofs` の付かない `scripts/ci-changes.mjs` の呼び出しがちょうど二つ (プルリクエストと push) あり、`--proofs` の付いた呼び出しがちょうど一つ (プルリクエスト) ある。`changes` のジョブは `git diff` を直接動かさない。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 引数なし | 0 でない終了コード、出力なし | I1 |
| `--proofs` だけ | 0 でない終了コード、出力なし | I1 |
| `--proofs <コミット>` (残りが一つ) | 0 でない終了コード、出力なし | I1 |
| `--proofs <前> <後> <余り>` (残りが三つ) | 0 でない終了コード、出力なし | I1 |
| `--proofs '' <後>` | 0 でない終了コード、出力なし | I1 |
| `<前> <後>` で `<前>` が無いコミット | 0 でない終了コード、出力なし | I1 |
| `0` が 40 個 と `<後>` | `true`、`git` を動かさない | I1 |
| いまの `ci.yml` | `--proofs` なしの呼び出しが二つ、ありが一つ、`git diff` なし、`paths-ignore` なし | I2 |

## 受けいれ条件

- A1: `scripts/ci-changes.test.mjs` に、[ADR 0101](0101-run-ci-for-documents-that-tests-read.md) の番号で I2 と I4 を名乗るテストが残っていない (`grep -n 'ADR 0101 I2\|ADR 0101 I4' scripts/ci-changes.test.mjs` が何も出さない)。

## テスト設計

I1 は、いまの `ADR 0101 I2: ...` の三つのテストの名前を付け直し、表の `--proofs` の行のうち足りないもの (`--proofs` だけ、残りが一つ、残りが三つ、空の引数) を足す。
`--proofs` の形のテストは、`ADR 0109 I1, ADR 0110 I1: ` で始まる名前にする。

I2 は、いまの `ADR 0101 I4: ...` のテストを `ADR 0110 I2: ...` に付け直す。
`--proofs` の付いた呼び出しがちょうど一つであることの確かめを足す。

テストは、実装の前に名前と確かめを足して、`--proofs` の付いた呼び出しを数える部分が、いまの `ci.yml` で通り、呼び出しを二つにした写しで落ちることを確かめる。

## トレードオフ

[ADR 0109](0109-run-the-lean-proofs-nightly.md) の採択の前に、この食い違いを [ADR 0109](0109-run-the-lean-proofs-nightly.md) に書くべきだった。
[ADR 0109](0109-run-the-lean-proofs-nightly.md) はコミット済みで変えられないので、別の ADR で記録する。

`--proofs` の形を別のスクリプトに分ければ、[ADR 0101](0101-run-ci-for-documents-that-tests-read.md) の不変条件は変えずに済んだ。
しかし、差分を取る手順 (`git diff --no-renames`、最初の push の扱い、失敗の扱い) が二つのスクリプトに重なり、片方だけを直す誤りが起きうる。
一つのスクリプトに置き、不変条件を書き直すほうを選ぶ。

## 参考文献

- [ADR 0101: テストとビルドが読む文書の変更では CI を省かない](0101-run-ci-for-documents-that-tests-read.md)
- [ADR 0109: Lean の証明の検査を夜間に動かす](0109-run-the-lean-proofs-nightly.md)
