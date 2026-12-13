# ADR 0106: 仕様書を英語を正として、日本語版と両方置く

Status: accepted

## 文脈

peg-hs の仕様書 `docs/specifications.md` は日本語で書いている。
`CLAUDE.md` の「言語」の節と `CONTRIBUTING.md` は、ADR と仕様書を日本語で書くと決めている。
一方、README と CONTRIBUTING は英語版と日本語版の両方を置き、記法の解説も `docs/syntax.md` と `docs/syntax.en.md` の両方を置いている。
README の英語版は、仕様書へのリンクに「in Japanese」と添えており、英語の読み手は仕様書を読めない。

指示者は、仕様書を日本語と英語の両方で用意し、英語を正とすると決めた。
この ADR は、二つの版の置き場所、食い違ったときの扱い、二つの版をそろえ続けるための決まりと検査を決める。

## 調査した事項

- `docs/specifications.md` は 510 行の日本語の文書である（`wc -l docs/specifications.md`）。
- `CLAUDE.md:23` は「ADR と仕様書は日本語で書く」、`CONTRIBUTING.md:230` は「ADRs and the specification (`docs/specifications.md`) are written in Japanese」、`CONTRIBUTING.ja.md:231` は「ADR と仕様書（`docs/specifications.md`）は日本語で書く」と書いている。
- `CONTRIBUTING.md:163` と `CONTRIBUTING.ja.md:164` は、ADR で仕様が変わったら `docs/specifications.md` と README の両方の版を同時に更新し、この三つを main で常に最新に保つと決めている。`CONTRIBUTING.md:173` と `CONTRIBUTING.ja.md:174` は、ADR を破棄した理由を `docs/specifications.md` に書くと決めている。
- `README.md:931` は「[docs/specifications.md](docs/specifications.md): the specification of the product (in Japanese)」、`README.ja.md:969` は「[docs/specifications.md](docs/specifications.md)：製品の仕様」と書いている。
- README と CONTRIBUTING は、英語版を `README.md` と `CONTRIBUTING.md`、日本語版を `README.ja.md` と `CONTRIBUTING.ja.md` に置いている。記法の解説は、日本語版を `docs/syntax.md`、英語版を `docs/syntax.en.md` に置いている。`docs/specifications.md:296-297` は、この二つを並べてリンクしている。
- 仕様書の中の ADR へのリンクは `[ADR 0043](adr/0043-adr-guard-v0.8.0.md)` の形で、一行に複数ある（`docs/specifications.md:12`）。アンカー付きの ADR のリンクはない（`grep -nE '\(adr/[^)]*#' docs/specifications.md` の出力は空）。
- 仕様書のコードブロックはバッククォート三つのフェンスで、フェンスの中に `#` で始まる行が一つある（`docs/specifications.md:306` の `# 加算式`）。
- `scripts/ci-changes.test.mjs:24` は、`docs/specifications.md` を文書だけの変更の例として使っている（[ADR 0101](0101-run-ci-for-documents-that-tests-read.md) の判定のテスト）。`git grep -n specifications -- '*.md' ':!docs/adr' ':!CONTRIBUTING*' ':!README*' ':!CLAUDE.md'` の出力は空で、ほかに仕様書のパスを書く文書はない。ADR は 43 本が仕様書へのリンクを持ち（`git grep -lE 'specifications\.md' -- docs/adr | wc -l`）、アンカー付きのリンクはない（`git grep -n 'specifications\.md#'` の出力は空）。
- `docs/specifications.md:13-18` は CI の判定を述べ、文書だけの変更ではビルドとテストのジョブを飛ばして `ci` は成功すると書いている。
- `.github/workflows/adr.yml` の `adr` のジョブは、文書だけの変更を含むすべての変更で動き（冒頭の注釈と `on:` の節）、main の必須の検査である（`docs/specifications.md:13`、[ADR 0072](0072-required-checks-for-auto-merge.md)）。`adr-guard` に、プルリクエストでは `pull_request.base.sha` と `pull_request.head.sha`、push では `event.before` と `sha` を渡している。[ADR 0101](0101-run-ci-for-documents-that-tests-read.md) の 68 行は、`adr.yml` の検査を文書だけの変更でも動かすと決めている。
- 全リポジトリ共通の `docs/` の構成（[dotfiles ADR 0129](https://github.com/tett23/dotfiles/blob/main/docs/adr/0129-standard-docs-layout.md)）は、仕様を `docs/specifications.md` に置くと決めている。

## 実装すること

### 置き場所

- 英語版を `docs/specifications.md` に置く。これが仕様書の正の版である。
- 日本語版を `docs/specifications.ja.md` に置く。README と CONTRIBUTING と同じく、英語版の名前に `.ja` を加えた名前とする。
- 今の日本語の `docs/specifications.md` を `docs/specifications.ja.md` に移し、その内容を英語に訳したものを `docs/specifications.md` に書く。訳すときは、振る舞い、数値、診断のコード、キー、既定値、ADR へのリンクを落とさず、足さず、弱めない。
- 記法の解説へのリンクは、英語版の仕様書では `docs/syntax.en.md` を先に、日本語版の仕様書では `docs/syntax.md` を先に置く。

### 食い違ったときの扱い

- 二つの版が食い違うときは、英語版を正とする。日本語版を英語版に合わせて直す。
- ADR と仕様書が食い違うときは、これまでどおり ADR を正とする（[dotfiles ADR 0129](https://github.com/tett23/dotfiles/blob/main/docs/adr/0129-standard-docs-layout.md)）。
- 二つの版の冒頭に、英語版が正であること、もう一方の版へのリンク、食い違いを見つけたら英語版に合わせることを書く。

### 更新の決まり

- 仕様書を変える変更は、同じプルリクエストで二つの版を変える。
- ADR を破棄した理由は、二つの版の両方に書く。
- ADR から仕様書へのリンクは、英語版（`docs/specifications.md`）を指す。今ある 43 本の ADR のリンクは変えない。

### 検査のスクリプト

`scripts/check-specification-translation.sh` を加える。
引数は二つのコミット `BASE` と `HEAD` で、`HEAD` の木の二つの版を比べ、`BASE` から `HEAD` への差分を見る。
次の三つの条件をすべて満たせば終了状態 0、どれかを満たさなければ、満たさない条件を標準エラーに書いて終了状態 1 で終わる。
引数の誤りは終了状態 2 とする。

1. **ADR へのリンク**：二つの版から、Markdown のリンクの先のうち正規表現 `\]\(adr/[0-9]{4}-[^)#]*\.md\)` に一致するものを、一行に複数あってもすべて取り出す。その多重集合が等しい。
2. **見出しの構成**：二つの版で、行頭がバッククォート三つで始まる行で開閉するフェンスの外にある、行頭の `#` の連なりの長さを、現れる順に並べた列が等しい。
3. **一方だけの変更**：`git diff --no-renames --name-only BASE HEAD` の出力に、二つの版のうちちょうど一方だけが含まれることはない。`BASE` が空か、0 を 40 個並べた文字列のときは、この条件を見ない。

### ワークフロー

- `adr.yml` の `adr` のジョブに、`adr-guard` の後の段として、このスクリプトを加える。`adr` のジョブは文書だけの変更でも動き、main の必須の検査なので、ci.yml の `ci` の `needs` は変えない。
- 引数は、プルリクエストでは `git merge-base` で求めた `pull_request.base.sha` と `pull_request.head.sha` の共通の祖先と `pull_request.head.sha`、main への push では `event.before` と `sha` とする。
- [ADR 0101](0101-run-ci-for-documents-that-tests-read.md) の `ci-changes.mjs` と ci.yml の `changes` のジョブは変えない。

### 文書の決まりの更新

- `CLAUDE.md` の「言語」の節を、「ADR は日本語で書く」「仕様書は英語版の `docs/specifications.md` を正とし、日本語版の `docs/specifications.ja.md` を置く」に改める。「ディレクトリ構成」の節に `docs/specifications.ja.md` を加える。
- `CONTRIBUTING.md` と `CONTRIBUTING.ja.md` の次の箇所を改める。
  - 言語の決まり（163、173、230 行と、日本語版の 164、174、231 行）を、上の決まりに合わせる。「この三つは main で常に最新」は、仕様書の二つの版と README の二つの版を数える書き方に直す。
  - CI の説明に、`adr` のジョブがこの検査を動かすことを加える。
- 仕様書の CI の説明（`docs/specifications.md:13-18` にあたる箇所）に、`adr` のジョブがこの検査を動かすことを加える。
- `.github/workflows/adr.yml` の冒頭の注釈に、この検査とこの ADR の番号を加える。
- `README.md` の仕様書へのリンクから「in Japanese」を外し、`README.ja.md` の仕様書へのリンクを `docs/specifications.ja.md` に変える。

## 実装しないこと

- ADR を英語で書くこと。ADR はこれまでどおり日本語で書く。
- 二つの版の文の対応を機械的に確かめること。訳の正しさは、変更のプルリクエストで精読して確かめる。
- 記法の解説（`docs/syntax.md` と `docs/syntax.en.md`）の名前と、どちらが正かを変えること。
- README と CONTRIBUTING の二つの版を、この検査の対象にすること。
- ほかの文書（`verification/README.md`、`docs/budgets.md` など）の英語版を置くこと。

## 不変条件

- `I1`: main のどのコミットでも、`docs/specifications.md` と `docs/specifications.ja.md` の ADR へのリンクの多重集合は等しい。
- `I2`: main のどのコミットでも、二つの版の、フェンスの外の見出しの段の列は等しい。
- `I3`: どのプルリクエストでも、マージの基点からの差分に、二つの版のうちちょうど一方だけが含まれることはない。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 二つの版が同じ ADR のリンクと同じ見出しを持つ | 終了状態 0 | I1, I2 |
| 一行に二つの ADR のリンクがあり、もう一方の版では二行に分かれている | 終了状態 0 | I1 |
| 英語版だけに ADR のリンクが一つ多い | 終了状態 1 | I1 |
| 日本語版だけに `###` の見出しが一つ多い | 終了状態 1 | I2 |
| 一方の版だけ、フェンスの中に `#` で始まる行がある | 終了状態 0 | I2 |
| 差分で英語版だけが変わった | 終了状態 1 | I3 |
| 差分で二つの版がどちらも変わった | 終了状態 0 | I3 |
| 差分で二つの版がどちらも変わらない | 終了状態 0 | I3 |
| `BASE` が 0 を 40 個並べた文字列 | 条件 3 を見ず、条件 1 と 2 だけで決まる | I3 |
| 引数が一つしかない | 終了状態 2 | なし |

## 受けいれ条件

- `A1`: `docs/specifications.md` が英語、`docs/specifications.ja.md` が日本語で、二つの版の冒頭に英語版が正であることが書かれている。
- `A2`: `CLAUDE.md`、`CONTRIBUTING.md`、`CONTRIBUTING.ja.md`、`README.md`、`README.ja.md`、`.github/workflows/adr.yml` の注釈が、上の決まりに改められている。
- `A3`: `adr` のジョブがこのスクリプトを動かし、実装のプルリクエストで通る。

## テスト設計

先に書き、いまの実装で失敗させる。

- `ADR 0106 I1, I2, I3: …` の名前で、`scripts/check-specification-translation.sh` のテストを、不変条件の表の各行について書く。I3 の行と `BASE` の行は、一時の git のリポジトリを作り、二つのコミットを作って確かめる（[ADR 0101](0101-run-ci-for-documents-that-tests-read.md) のテストと同じ作り方）。いまはスクリプトがないので失敗する。
- テストは、[ADR 0101](0101-run-ci-for-documents-that-tests-read.md) の `ci-changes.test.mjs` と同じく Node の組み込みのテストで書き、`adr` のジョブで動かす。
- `A3` は、実装のプルリクエストの CI の `adr` のジョブの記録で確かめる。
- `A1` と `A2` は、実装のプルリクエストで文書を読んで確かめる。英語版の訳は、close-reading スキルで日本語版と突き合わせて精読する。

## トレードオフ

- 仕様書を変えるたびに二つの版を書くので、変更の手間が増える。訳の食い違いのうち、リンクと見出しの構成で見つからないもの（文の意味の違い）は、精読に頼る。
- ADR は日本語、正の仕様書は英語になるので、仕様を ADR から作り直すときに訳す手間が入る。
- 日本語の ADR から仕様書へのリンクは、英語版を指す。[ADR 0084](0084-english-version-of-the-syntax-guide.md) は、記法の解説で日本語版の名前 `docs/syntax.md` を残し、日本語の文書からのリンクを保つ方を選んだが、ここでは正の版を `docs/specifications.md` に置くことを優先する。

## 参考文献

- [ADR 0072](0072-required-checks-for-auto-merge.md)：自動マージの必須の検査
- [ADR 0084](0084-english-version-of-the-syntax-guide.md)：記法の解説の英語版
- [ADR 0101](0101-run-ci-for-documents-that-tests-read.md)：テストが読む文書の CI
- [dotfiles ADR 0129](https://github.com/tett23/dotfiles/blob/main/docs/adr/0129-standard-docs-layout.md)：`docs/` の標準の構成
