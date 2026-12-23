# peg-hs 仕様書

この文書は、仕様書の日本語版である。
正の版は英語版の [docs/specifications.md](specifications.md) である。
二つの版が食い違うときは英語版を正とし、日本語版を英語版に合わせて直す（[ADR 0106](adr/0106-english-specification-with-a-japanese-translation.md)）。

peg-hs は、PEG（Parsing Expression Grammar）の定義から Haskell のパーサーを生成するツールチェーンである。
標準的な PEG の全構文に加えて左再帰を受理し、文法定義ファイルから Haskell ソースコードを生成する。
最初の利用者は組版システム Golem だが、peg-hs 自体は Golem に依存しない汎用ライブラリとして開発する。

この文書は、peg-hs の能力、配布の形、意図的に採用しなかったもの、設計原則、モジュール構成、開発順序を定める。
実装の詳細は書かず、それを定めた ADR（Architecture Decision Record、設計の決定の記録）へのリンクで示す。
ADR は `docs/adr/` に連番で置く。
コミットした ADR は、ステータスの行の変更とリンクだけの変更を除いて変更しない。
性能の判断の根拠にした計測の記録は `docs/benchmarks/` に置き、これもコミットした後は変更しない。
この二つの決まりは [adr-guard](https://github.com/tett23/adr-guard) v0.14.0 が pre-commit のフックと CI で検査する（[ADR 0043](adr/0043-adr-guard-v0.8.0.md)、[ADR 0047](adr/0047-adr-guard-v0.8.1.md)、[ADR 0059](adr/0059-adr-guard-v0.8.2.md)、[ADR 0060](adr/0060-adr-guard-v0.8.3.md)、[ADR 0076](adr/0076-adr-guard-v0.10.0.md)、[ADR 0127](adr/0127-update-adr-guard-to-v0.14.0.md)）。
`adr` のジョブは `scripts/check-specification-translation.sh` も動かし、仕様書の二つの版が同じ ADR へのリンクと同じ見出しの構成を持つこと、変更が二つの版の一方だけを変えないことを確かめる（[ADR 0106](adr/0106-english-specification-with-a-japanese-translation.md)）。
プルリクエストは、main の必須のチェック（`adr` と `ci`）が通ると自動でマージする。
`ci` は CI のジョブの結果をまとめるジョブである（[ADR 0072](adr/0072-required-checks-for-auto-merge.md)）。
CI は、プルリクエストと main への push のどちらでも、変更がビルドとテストを要るかを `scripts/ci-changes.mjs` で判定する。
文書（`docs/` の下と `.md` のファイル）のうちビルドかテストが読まないものだけの変更では、ビルドとテストのジョブを飛ばし、`ci` は成功する。
ビルドかテストが読む文書は入力の一覧として `scripts/ci-changes.mjs` に置き、いまは `docs/syntax.md`、`docs/syntax.en.md`、`README.md`、`README.ja.md`、`editors/README.md`、`conformance/commonmark/tabs/*.md`、`docs/audits/2026-11-07-inj-module.hpeg.txt`、`packages/*/CHANGELOG.md`、`docs/budgets.md` である。
これらを変えたときは、ビルドとテストが動く（[ADR 0101](adr/0101-run-ci-for-documents-that-tests-read.md)、[ADR 0102](adr/0102-judge-performance-budgets-in-ci.md)）。
絶対値の性能目標と、CI での性能のゲートは、[`docs/budgets.md`](budgets.md) の予算に限って置く（[ADR 0007](adr/0007-performance-discipline.md)、[ADR 0103](adr/0103-performance-budgets-as-an-exception-to-adr-0007.md)）。
性能の予算の合否は、GitHub Actions の `ubuntu-latest` のランナーでの計測で決める。
手元の計測は参考の値であり、合否には使わない。
予算は、決めた ADR の受けいれ条件と [`docs/budgets.md`](budgets.md) の両方に書く。
予算を置く ADR は、その予算を CI で測る方法と、どのイベントで測るかを、同じ ADR で決める（[ADR 0102](adr/0102-judge-performance-budgets-in-ci.md)）。
言語サーバーの編集応答時間は、Memo と Golem の各文法で、先頭、中ほど、末尾を編集し、診断までと semantic tokens を返すまでの計 12 件を測る。
各ケースの値は、標本ごとの1回あたりの時間から求めた中央値である（[ADR 0099](adr/0099-open-an-issue-for-lsp-median-latency.md)）。
計測の手順は `scripts/lsp-measure.sh` にまとめ、プルリクエストの判定、main の計測、予算のコマンド `scripts/lsp-budget.sh` が共有する（[ADR 0102](adr/0102-judge-performance-budgets-in-ci.md)）。
計測に影響する変更を含むプルリクエストでは、CI の `lsp-latency` のジョブが、ベースとヘッドを同じランナーで測る。
Memo の文法は両版ともベースのものを使う。
ヘッドの 12 件のどれかの中央値が 16 ms を超えるか、12 件がそろわないとき、ジョブは失敗し、必須の検査 `ci` も失敗する。
ベースの値は比べるためだけにジョブサマリーに出し、ベースを測れなかったときもジョブの結果は変わらない。
計測に影響しない変更では、測らずに成功する（[ADR 0102](adr/0102-judge-performance-budgets-in-ci.md)）。
計測に影響する変更が main に入ったときも測り、中央値が 16 ms を超えたケースを、一つの issue にまとめる。
実行環境による揺れも含め、一度の超過で記録する（[ADR 0099](adr/0099-open-an-issue-for-lsp-median-latency.md)）。
Haskell と Node.js のテストスイート全体のスキップ合計件数も、0 件以下の予算として [`docs/budgets.md`](budgets.md) に置き、`scripts/test-skip-budget.sh` で計測する（[ADR 0151](adr/0151-enforce-zero-test-skips-budget.md)）。
プルリクエストと push では `test`、`peghs`、`editors` の各ジョブがスキップを 1 件でも検出すると失敗し、main への push では `budget-measure` と `budget-report` が [`docs/budgets.md`](budgets.md) の予算を計測して違反を issue に記録する。

## 目的

PEG は、文法を「入力をどう読むか」の手順として書く形式である。
選択肢を書いた順に試し、最初に成功したものを採る（順序付き選択）ので、文法が曖昧になることがなく、小さな文法を組み合わせて大きな文法を作れる。
一方で、規則が自分自身の呼び出しから始まる形（**左再帰**）は、素朴な実装では無限再帰に陥る。
左結合の演算子や左結合の後置構文（メソッド呼び出し、添字、フィールド参照）は左再帰で書くのが自然であり、この制限は文法を書く側に不自然な書き換えと結果の再結合を強いてきた。
peg-hs は左再帰を意味論のレベルでサポートし、文法を自然な形のまま書けるようにする。

パーサーは実行時にコンビネータで組み立てるのではなく、文法定義ファイルからソースコードとして生成する。
生成されたコードはリポジトリにコミットでき、レビューと版管理の対象になる。
生成したパーサーが依存するのは実行時ライブラリ peg-runtime だけなので、利用者のプロジェクトは peg-hs の生成器そのものに依存しない。

パッケージは Hackage で公開し、ライセンスは MIT とする（[ADR 0009](adr/0009-hackage-publication.md)）。
公開の形と版の付け方は「配布と版」の節に定める。

## 能力

### 受理する文法

Ford が定義した標準 PEG の全構文を受理する。

- 逐次、順序付き選択 `/`
- 繰り返し `*` `+`、省略 `?`
- 先読み述語 `&` `!`
- 任意の一文字 `.`、リテラル、文字クラス
- 直接と間接の左再帰を含む規則

左再帰の意味論は Medeiros らの bounded left recursion に従う（[ADR 0001](adr/0001-bounded-left-recursion.md)）。
この意味論では、左再帰の規則を「一回だけ展開した結果」から始め、展開の回数を増やしながら、より長く読めなくなるまで結果を育てる。
`E <- E '+' n / n` のような直接左再帰は左結合の構文木を生じ、複数の規則にまたがる間接左再帰も同じ意味論で扱う。
nullable な式（空文字列を受理しうる式）を前置した左再帰（隠れ左再帰）も同じ意味論の下で動作することを目標とし、テストで確認する。
左再帰の規則が何段入れ子になっても、評価の回数は段の数と入力の長さに比例する範囲に収まる（[ADR 0024](adr/0024-discard-seed-dependents-only.md)）。
回復するモードでは、`%recover l R` を持つ `e ^l` は `e` が失敗した位置で `R` を試すので、`e / R` のように振る舞う。
左再帰に関与する規則の判定は、この `R` への呼び出しも左端の呼び出しに数え、回復の規則を経由して同じ位置に戻る規則も左再帰の規則とする（[ADR 0095](adr/0095-left-recursion-through-recovery-rules.md)）。
これにより、回復するモードの解析は同じ位置に戻っても終わる。
引数付き規則と `%nomemo` の規則に対する制約も、こうして数えた規則に及ぶ。

文法の式の入れ子の深さは 256 段までとする。
群の括弧、前置と後置の演算子（`&`、`!`、`$`、`*`、`+`、`?`）、ラベル（`^`）、雛形の呼び出しの引数が、それぞれ一段ずつ数える。
上限を超えた文法は、超えた段の位置で `the expression nests deeper than 256` の誤りになる。
記法のパーサーは上限を超える段に入る手前で止まるので、深い入れ子を拒むまでの時間は入力の長さに比例する範囲に収まる。
`gen`、`fmt`、`lint`、`parse`、言語サーバー、wasm のどれも、この上限で文法を拒む。
上限は変えられない（[ADR 0080](adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)）。

標準 PEG の外側の拡張として、次の四つを受理する（[ADR 0012](adr/0012-context-sensitive-extensions.md)）。
CommonMark のように、字下げの幅や開いた括弧の数といった文脈で読み方が変わる言語を書くためのものである。
どれも「規則の結果は、規則、引数、位置の組と、解析環境だけの関数である」という不変条件を保つ。
この不変条件があるので、同じ規則を同じ位置で評価した結果を覚えて使い回す仕組み（**メモ化**）と、左再帰の結果を育てる仕組みの前提が壊れない。

- **意味述語** `&{ 式 }` `!{ 式 }`：左にある束縛などを参照する純粋な真偽式
- **引数付き規則** `Name(式)`：値の引数を取る規則。引数が違えば別の結果として覚える。左再帰への関与は禁止
- **解析環境** `%env 型`：解析全体で不変な値を入口から渡し、`_env` で参照する
- **桁の参照** `_col`：評価位置の桁。`%tabstop N` でタブの幅を指定する。タブの一部だけを字下げとして読む場合も扱う（[ADR 0018](adr/0018-tab-partial-consumption.md)）

メモ化は繰り返しにも効く。
繰り返しのメモ化が有効なとき、`*` と `+` のある位置から後ろの部分（繰り返しの残り）を、位置ごとに高々一回だけ評価し、引数付き規則では引数の組ごとに高々一回だけ評価する。
この回数は、繰り返しを右再帰の規則に書き換えた場合と同じである（[ADR 0122](adr/0122-memoise-repetitions.md)）。
`%nomemo` の規則の中の繰り返しと、繰り返しより外の束縛を述語か引数で参照する繰り返しと、`%nomemo-repeat` で指定した繰り返し（[ADR 0129](adr/0129-selectively-disable-repetition-memoisation.md)）は、呼ばれるたびにループで評価する。
このループは入力の長さの二乗の時間がかかりうる。

記法の利便のために、次の三つを持つ。

- **単位の値**：アクションを省略した選択肢は、値を持つ要素がちょうど一つならその値を返す。このとき、束縛していない `()` の値は数えない（[ADR 0030](adr/0030-unit-values-are-not-counted.md)）
- **使われない値**：テキストキャプチャ `$e` の中、先読みの中、アクションを書いた選択肢の束縛していない要素のように、値が使われない位置の式は、値の型が選択肢の間で食い違っていても誤りにしない（[ADR 0026](adr/0026-discard-unused-values.md)）
- **規則の雛形** `Name<式, ...>`：規則や式を引数に取る規則。引数の組ごとに普通の規則へ生成時に展開するので、展開した規則にもメモ化と左再帰の意味論がそのまま効く（[ADR 0031](adr/0031-rule-templates.md)）。雛形の引数は呼び出し元の引数を使え、雛形は値の引数（`Name<p>(n :: Int)`）も持てる。展開した規則は、それらを引数に持つ引数付き規則になる（[ADR 0055](adr/0055-templates-and-parameterized-rules-in-stages.md)）

規則名と束縛名には Unicode の英字と数字を使える（[ADR 0020](adr/0020-unicode-identifiers-self-hosted.md)）。

### 生成するコード

生成器は文法定義ファイル（`.hpeg`）を読み、単一の Haskell モジュールを出力する。

- 各規則はユーザーが指定した結果型を持ち、パーサーは中間表現を経由せず、利用者の定義した構文木の型（AST）の値を直接返す（[ADR 0003](adr/0003-typed-semantic-actions.md)）
- 生成コードは peg-runtime の上で動く薄いコードとし、メモ化と左再帰の機構は peg-runtime が担う
- 生成モジュールは、開始規則の入口 `parse :: Text -> Either ParseError a` を公開する。入口は入力の全体の消費を要求する。`%entry` で、ほかの規則にも入口を作れる。エクスポートの範囲、生成器の内部の名前と利用者の名前が衝突しない仕組み、位置の数え方は [ADR 0014](adr/0014-generated-module-api.md) に定める
- 入口は `Text` だけを受け取る。ファイルなどから読んだ UTF-8 のバイト列は、peg-runtime の `decodeInput :: ByteString -> Either Utf8Error Text` で `Text` に直してから入口に渡す。`decodeInput` は先頭の BOM を除き、UTF-8 として正しくない入力では最初の正しくない列の先頭の位置を `Utf8Error` で返す。この位置は、BOM を除いた後のバイトで `ParseError` の位置と同じく数える。`renderUtf8Error` は、それを `行:桁: invalid UTF-8` の一行にする（[ADR 0093](adr/0093-utf8-bytestring-input.md)）
- アクションに書いた Haskell の式が型の誤りを起こすと、GHC はそれを `.hpeg` ファイルの行と桁で報告する（[ADR 0014](adr/0014-generated-module-api.md)）
- 文法に埋め込んだ Haskell（verbatim ブロック、アクション、意味述語、`%env`）は、生成したモジュールをコンパイルして使うときに利用者の権限で動く。これが信頼境界である。埋め込みのブロックの外の値（`%module` の値、`%export` の項目、文法のファイルと出力のファイルの名前）も、生成したモジュールに入る。peg-hs はそれらを検査して、Haskell の宣言として読める値を拒む。`%module` の値は、ドットで区切った Haskell のモジュール名でなければならない。`%export` の項目は、エクスポートの一覧の項目の字句の形（修飾してもよい名前、型の名前に `(..)` か名前と括弧で囲んだ演算子の並びを続けたもの、括弧で囲んだ演算子、それらの前に `type` か `pattern` を付けたもの、`module` とモジュール名）のどれかでなければならない。修飾した `do` と `(->)` などの予約記号は拒否する。修飾した `mdo` は `RecursiveDo` または `DoRec` が有効なとき、`(-<)` などの矢印演算子は `Arrows` が有効なときに拒否する。判定には文法の `%language` を記述順に適用する。生成後に GHC に渡した拡張オプションによって、同じ項目の解釈が変わることがある。どちらの誤りも値の位置で報告する。ファイルの名前が制御文字（U+0000 から U+001F と U+007F）を含むときは、1 行 1 桁の誤り `the file name contains a control character` とし、何も生成しない（[ADR 0080](adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)）
- `%language` で、生成モジュールの言語拡張を有効にできる。生成コードの意味を変える `RebindableSyntax` は拒否する（[ADR 0016](adr/0016-language-extensions.md)）
- `%nomemo` で、規則ごとにメモ化を外せる。左再帰に関与する規則には指定できない（[ADR 0006](adr/0006-memoization-control.md)、[ADR 0017](adr/0017-nomemo-implementation.md)）
- `--strip-labels MODULE` で指定する生成先にも `%module` と同じモジュール名の字句規則を適用する。不正な名前を渡すと生成を拒否する（[ADR 0097](adr/0097-verify-hpeg-and-generated-haskell-in-lean.md)）。
- 規則の引数名と列の束縛名が Haskell の予約語なら、宣言の組み立て時に診断を返し、生成しない。`mdo` と `rec` は `RecursiveDo`、`proc` と `rec` は `Arrows` が有効なときに予約語として扱い、無効になれば通常の名前として扱う。引数名の `_` はワイルドカードとして受理し、メモ化キーの対応する値と型を `()` にする。列の束縛名の `_` は生成器用の名前として既存の規則検査で拒否する（[ADR 0097](adr/0097-verify-hpeg-and-generated-haskell-in-lean.md)）。
- `peg-hs gen --export NAME` で、入口と `%syntax` の名前のうち公開するものを選べる。`%export` の名前は常に公開する。選ばなかった名前からしか参照されない宣言（規則、メモ表の欄、種類の定数など）は出力しない。生成器が定義しない名前は誤りとする（[ADR 0061](adr/0061-select-generated-exports.md)）
- `--export` で宣言を削った生成モジュールは、使われない import とトップレベルの束縛の警告を出さない。削った規則のアクションだけが使っていた verbatim ブロックの部分が使われなくなり、生成器は Haskell を解析しないので、どれがそうかを知れないためである（[ADR 0062](adr/0062-warnings-of-pruned-generated-modules.md)）
- `%syntax` の文法では、型注釈のない規則の、アクションを省略した選択肢の値は、要素の値によらず `()` になる。要素は値を捨てて生成し、束縛した要素は意味述語と引数のためにこれまでどおり束縛する。`%syntax` のない文法と、型注釈（`:: ()` を含む）のある規則は、この規則の対象にならない（[ADR 0068](adr/0068-untyped-rules-in-syntax-grammars.md)）
- `%syntax` のない文法で、型注釈がなく、どの選択肢もアクションを持たない規則は、選択肢の値から型を決める。どの選択肢も `()` 以外の値を持たなければ `()`、どの選択肢も `()` 以外の値をちょうど一つ持ち、型がすべて同じならその型（推論）、それ以外は規則ごとに生成した代数的データ型である。規則が互いを呼ぶので、`()` かどうかの不動点と、推論した型の不動点の二段で決める。型は空白を除いた文字列で比べ、別名は別の型とみなす。比べられなければ生成する側に倒すので、分類で生成モジュールの型が合わなくなることはない。生成する型の名前は規則名の先頭を大文字にしたもの（大文字のない規則名には `Rule'` を付ける）で、選択肢ごとに構築子を持ち、構築子の引数は選択肢の `()` 以外の値を現れる順に並べたものである。構築子の既定の名前は、選択肢が一つなら型の名前、二つ以上なら型の名前に選択肢の番号を付けたもので、選択肢の末尾の `@名前` で変えられる。構築子が一つで引数が一つの型は `newtype` にする。生成する型は既定で `Eq` と `Show` を導出し、`%deriving` で導出するクラスを変える。生成する型は構築子ごと公開し、`--export` で入口を絞ったときは、公開する入口の型から辿れる型だけを公開する。生成できていた文法の生成コードは、この規則で変わらない（[ADR 0075](adr/0075-generated-types-for-rules-without-actions.md)）

生成モジュールの先頭のコメントには、そのモジュールが要る peg-runtime の版の範囲を `peg-runtime >=0.1 && <0.2` の形で書く（[ADR 0046](adr/0046-docs-cli-and-ci-before-v0-1-0.md)）。
生成コードは、peg-runtime のうち生成コードのためだけにある内部向けのモジュール（`Peg.Runtime.Internal`）を使う。
このモジュールを変えると、古い生成物が新しい peg-runtime で動かなくなりうる。
そのため、範囲は互換が崩れるときにだけ上げ、このモジュールの変更は PVP の上でメジャーの変更として扱う。

生成器は、同じ文法と同じ引数からバイト単位で同じ出力を生成する。
ただし、生成モジュールは `peg-hs gen` に渡された文法と出力のパスを、渡されたとおりに記録する。
GHC の誤りの位置を `.hpeg` の行で示すためである。
そのため、絶対パスを渡すと機械ごとに出力が変わる。
生成モジュールをコンパイルするパッケージのディレクトリからの相対パスで渡せば、機械によらず同じ出力になり、エディタも誤りの位置を開ける（[ADR 0046](adr/0046-docs-cli-and-ci-before-v0-1-0.md)）。

### ほかのファイルの規則の取り込み

文法は、ほかのファイルの規則を取り込める（[ADR 0092](adr/0092-import-rules-from-other-grammars.md)）。
規則を取り込まれるファイルを**ライブラリ**と呼ぶ。
ライブラリは、引数のない `%library` を書いた `.hpeg` ファイルで、`%library`、コメント、規則（型注釈、定義、雛形、引数付き規則）だけを持つ。
ほかの指示、verbatim ブロック、`%import` は、その位置の誤りとする。
`%module` を書いた文法（根の文法）は、`%import パス` を一行に一つ、何度でも書ける。

- **パス**：根の文法のディレクトリからの相対パスである。検索パスは持たない。`/` で区切った一つ以上の部分からなり、`/` で始まらず、各部分は空でない ASCII の英字、数字、`_`、`-`、`.` の並びで `.` と `..` ではなく、最後の部分は `.hpeg` で終わる。外れるものは `%import` の引数の位置の誤りとする。そのため取り込めるのは根の文法のディレクトリとその下のファイルだけで、パスを書いたとおりに比べれば同じファイルかどうかが決まる。パスのどの部分もシンボリックリンクであってはならず、リンクは辿らずに `cannot import P: it is a symbolic link` の誤りにする。読めないファイルは `cannot import P: no such file`、`%library` のないファイルは `P is not a library: it has no %library directive`、同じパスの二度目は `P is imported twice` の誤りにする
- **名前**：根の文法とライブラリの規則は一つの名前の集まりになり、修飾名も選んだ規則だけの取り込みも持たない。同じ名前の規則が二つのファイルにあれば、後に読んだほうの定義の位置で `duplicate definition` の誤りにする。読む順は根の文法、ライブラリを `%import` の順である。ライブラリの規則が呼べるのは同じライブラリの規則だけで、ほかは `undefined rule` の誤りにする。根の文法は取り込んだ規則と雛形を自分の規則と同じに呼べ、指示で名指しできる。根の文法から到達しないライブラリの規則は、誤りにせず、生成もしない
- **単独の検査**：ライブラリはそれだけで検査できる。その検査は、根の文法がないと決まらない検査（開始規則と到達、規則の値と型）をしない
- **生成**：出力は単一のモジュールで、規則を根の文法、ライブラリを `%import` の順に並べてから、これまでと同じ検査と生成にかける。モジュールについての決定（モジュール名、言語拡張、`%env`、`%syntax`、`%deriving`、`%export`、`%safe`、`%recover`）は根の文法だけが下し、ライブラリの Haskell の名前は根の文法のモジュールの中で解決される。ライブラリのアクションの `{-# LINE #-}` は、根の文法のパスのディレクトリに `%import` のパスを `/` でつないだパスを指す
- **位置**：誤りと警告は、それが起きたファイルで報告する。peg-grammar の位置 `Loc` は、行と桁に加えて、根の文法（`0`）か何番目の `%import` のライブラリかを持つ。診断の文言は別のファイルを指す位置にファイル名を添え、同じファイルの位置は行と桁だけを書く（[ADR 0096](adr/0096-file-names-of-positions-in-messages.md)）

ライブラリを `peg-hs gen` に渡すと、これまでどおり `missing %module directive` になる。

自己記述パーサーの `Peg.hpeg` と `PegSyntax.hpeg` は、`PegRules.hpeg` の規則を共有する
（[root ADR 0125](adr/0125-write-the-syntax-tree-variant-in-hpeg.md)）。
二つの根の文法にそれぞれ `TopItem` と、それを呼ぶ同じ `File` を定義する
（[root ADR 0132](adr/0132-keep-file-and-topitem-in-the-root-grammars.md)）。
構文木の根の文法は、誤りからの回復に使う規則も定義する。

### ビルドの中での生成

コマンドで生成してコミットする代わりに、利用者の cabal パッケージのビルドの中で文法からモジュールを生成することもできる（[ADR 0085](adr/0085-generate-modules-in-the-build-with-setup-hooks.md)）。
パッケージ peg-hooks の `Peg.Hooks` は、`build-type: Hooks`（Cabal 3.14 からの SetupHooks）のためのフック `pegSetupHooks :: [Grammar] -> SetupHooks` を出す。
`Grammar` は、文法のファイルのパス（パッケージの根からの相対パス）と、生成するモジュールの名前の組である。
利用者は、この値を自分の `SetupHooks.hs` の `setupHooks` にする。
ほかのフックとは `<>` でつなぐ。

フックは、文法のそれぞれについて、ビルドの前の規則（pre-build rule）を一つ登録する。
規則は、文法のファイルと文法が取り込むライブラリのファイルを入力とし、コンポーネントの autogen のディレクトリのモジュールを出力とする（[ADR 0092](adr/0092-import-rules-from-other-grammars.md)）。
規則は文法を読み、`peg-hs gen` と同じ検査をしてモジュールを書く。
`peg-hs gen` と規則は、peg-codegen の同じ公開の関数（`generateWithWarnings`）を使う。
モジュールの `{-# LINE #-}` は、文法を `Grammar` に書いたパスで指し、生成したモジュール自身をパッケージの根からの相対パスで指す。
誤りは `renderDiagnostic` の形で標準エラーに出し、ビルドを止める。
ラベルの警告は `peg-hs gen` と同じ形で出し、ビルドは続ける。
文法の `%module` が `Grammar` のモジュールの名前と違うときは、`%module` の位置の誤りとしてビルドを止める。
`--Werror`、`--strip-labels`、`--export`、`--debug-entry` に当たるものはない。
規則は、モジュールを `autogen-modules` に書いたコンポーネントにだけ登録する。
peg-hooks の版が変わると、cabal は setup スクリプトをビルドし直し、規則はモジュールを生成し直す。

文法のファイルと、文法が取り込むライブラリのファイルは `.cabal` の `extra-source-files` に書く。
書かないと、cabal は文法の変更を見ず、古いモジュールのままビルドする。
利用者は `cabal-version: 3.14` 以上と、Cabal 3.14 以上を setup の依存に使える cabal-install が要る。
GHC 9.10 に付属する Cabal は 3.12 なので、最初のビルドで Cabal をソースからビルドする。

生成モジュールは GHC 9.10、9.12、9.14 でコンパイルできる（[ADR 0045](adr/0045-fixes-before-v0-1-0.md)）。CI で確かめるのは ghcup の recommended の版（9.10）だけで、9.12 と 9.14 は v0.1.0-rc2 まで確かめた（[ADR 0057](adr/0057-recommended-ghc-only.md)）。

### ロスレスな構文木

`%syntax` を書いた文法では、型付きの値の入口に加えて、元の文字列を一文字も失わない構文木（**CST**、具象構文木）を返す入口を生成する（[ADR 0019](adr/0019-lossless-syntax-tree.md)）。
規則の呼び出しがノードに、終端の一致がトークンになり、空白やコメントの規則も木に残る。
木を連結すると、元の入力に戻る。
木の各ノードから親と絶対位置をたどれ、束縛ごとに型の付いた取り出し関数が生成される。
lint や formatter のように、空白とコメントを扱う用途のためのものである。

種類、子のラベル、トークンのテキストだけを使う走査では、`Peg.Runtime.Syntax.syntaxGreen :: SyntaxNode -> GreenNode` でルートや部分木が保持する green node を定数時間で取り出せる。
`greenNodeChildren` は子を入力順に返し、それぞれに束縛のラベルがあれば付ける。
現在のノードの絶対位置、親、親の中でのラベルは、そのノードの `SyntaxNode` ビューから取得する。 [ADR 0134](adr/0134-expose-the-green-syntax-tree.md)

構文木だけを使う文法は、`%syntax` を付けて型注釈もアクションも書かずに書ける。
型注釈のない規則の値は、キャプチャや型注釈のある規則の呼び出しを含んでも `()` になり、利用者は値を構文木から取り出す（[ADR 0068](adr/0068-untyped-rules-in-syntax-grammars.md)）。
構文木を作る費用はこの書き方でも変わらないので、速さが要る文法は `%syntax` を付けずに型注釈とアクションを書く。

### 静的検査

生成器は文法を検査し、次の問題をコード生成前に報告する。

- 未定義の非終端の参照
- 開始規則から到達不能な規則
- nullable な式の繰り返し（`e*` で `e` が空文字列を受理する形。実行時の無限ループになるため拒否する）
- 同じ規則を二度挙げた `%entry`（[ADR 0038](adr/0038-label-check-precision-and-strip-labels-entries.md)）
- コードから見えない束縛の参照。意味述語と規則の引数が右にある束縛（自分の束縛を含む）を参照する、括弧の内側の束縛（生成コードが束縛しない）を参照する、ほかの選択肢の束縛を参照する、の三つを、コードの中の名前の位置で報告する。コードの名前は字句の水準で読み、文字列、文字、コメント、修飾名、フィールドの選択の中の名前は参照と見なさない。規則の中で束縛していない名前は検査しない（[ADR 0082](adr/0082-static-check-of-binding-references.md)、[ADR 0083](adr/0083-bindings-inside-a-group-are-not-visible.md)）

ラベル（次の「構文エラーからの回復」の節）の位置が安全かも検査し、危険かもしれないラベルを警告する（[ADR 0028](adr/0028-label-safety-check.md)）。
ラベルが安全であるとは、ほかのラベルをすべて外した文法の上で、そのラベルを外しても受理する言語が変わらないことである（[ADR 0029](adr/0029-label-safety-implementation-deviations.md)）。
検査は、ほかのラベルを外した文法の上で各ラベルを判定するので、ほかのラベルの有無で判定は変わらない（[ADR 0087](adr/0087-other-labels-do-not-change-the-label-check.md)、[ADR 0088](adr/0088-correct-the-second-example-of-adr-0087.md)）。
すべてのラベルが安全なら、ラベルを付けた文法と外した文法は同じ言語を受理する。
検査は近似であり、安全と判定したラベルは安全だが、安全なラベルに警告することがある。
近似を詰めるために、規則の呼び出しを越えて共通の接頭辞を除いて比べ、`&{ False }` のような定数の意味述語を解釈し、先頭のリテラルが確定していれば二文字目以降も使って比べる（[ADR 0038](adr/0038-label-check-precision-and-strip-labels-entries.md)）。
作者が確かめたラベルは `%safe` で警告を止める。

### エラー報告

失敗の表現はラベル付き失敗（labeled failures）の型を持つ。
失敗は、解析が最も先まで進んだ位置（最遠到達位置）と、その位置で期待していたもの（失敗した終端の集合、期待集合）を報告する（[ADR 0005](adr/0005-error-reporting.md)）。
位置情報はバイトオフセットと行と桁の両方を保持する（[ADR 0008](adr/0008-source-positions.md)）。
文法の作者は、`%expect` で規則に**表示名**（誤りの表示で規則を指す名詞句）を付けられる（[ADR 0089](adr/0089-rule-names-and-label-messages-in-errors.md)）。
表示名を持つ規則の中で最も遠い失敗が規則の始まりの位置にあれば、その位置の期待集合を表示名だけに置き換える。
規則がいくらか読んだ後の失敗は置き換えない。
表示名は期待集合の中で終端より先に並び、受理する言語と最遠到達位置を変えない。
`renderParseError` は、失敗を `行:桁: expected A, B or C` の形の文に直す（[ADR 0014](adr/0014-generated-module-api.md)）。
解析がラベルの送出で失敗し、送出されたラベルに `%message` の**文言**があれば、`行:桁: expected A, B or C` の代わりに `行:桁: 文言` の形にする（[ADR 0089](adr/0089-rule-names-and-label-messages-in-errors.md)）。

### 構文エラーからの回復

文法の作者は、そこで失敗したら構文エラーである位置に `e ^label` を書き（**ラベル**）、ラベルごとに回復の規則を `%recover` で与える（[ADR 0021](adr/0021-error-recovery.md)）。
送出されたラベルは順序付き選択の後戻りを止める。
回復するモードの入口は、回復の規則で入力を同期の位置まで読み飛ばして解析を続け、構文エラーの列を返す。
`%syntax` の文法では、回復した範囲を誤りのノードとして含む構文木を、どの入力に対しても返す。
構文木のロスレス性は、エラーを含む入力でも成り立つ。
回復しないモードの入口は、最初の失敗で停止し、送出されたラベルとその文言を失敗に含める。
回復した構文エラーも、ラベルの文言を持つ。
ラベルを付けた式の値が使われない位置では、回復の規則の値も、ラベルを付けた式の値も捨てる。
そのため、二つの値の型が違っても、生成したパーサーはコンパイルできる（[ADR 0021](adr/0021-error-recovery.md)、[ADR 0026](adr/0026-discard-unused-values.md)、[ADR 0094](adr/0094-fixes-of-recovered-labels-duplicate-alternatives-and-incremental-quotes.md)）。
`renderSyntaxError` は、構文エラーを `renderParseError` と同じ形の文に直す（[ADR 0089](adr/0089-rule-names-and-label-messages-in-errors.md)）。

### GHC を使わない解析

文法を解釈して入力を解析するインタプリタを、peg-grammar の `Peg.Grammar.Interpret` に持つ（[ADR 0090](adr/0090-grammar-interpreter-without-ghc.md)）。
インタプリタは GHC を呼ばない。
規則のパーサーを、生成コードと同じ peg-runtime の関数で実行時に組み立て、同じ実行の関数で走らせる。
左再帰、メモ化、ラベル、回復、期待集合は生成コードと同じ実装を通るので、解釈できる文法では、拒否のときの `ParseError` と受理のときの構文木が、生成したパーサーのものと一致する。
`%syntax` のない文法も、`%syntax` を加えた文法として構文木を作る。
回復するモードの木と `SyntaxError` の列も返す。
規則を包むメモ化の関数の選択と、構文木の子に束縛の名前を付ける要素の選択は、peg-grammar の関数を生成器と共有する。

アクションの値は返さない。
アクションと verbatim ブロックは Haskell のコードなので読まない。
ただし、型注釈とアクションのない規則の値は文法だけから決まるので、`interpretValueRecover` が、回復するモードの木と誤りに添えて JSON で返す（[ADR 0105](adr/0105-json-output-of-the-parse-command.md)、[解析の JSON](#解析の-json)）。
意味述語と規則の引数も Haskell の式だが、次の形のものだけを評価する。

- 述語：`True`、`False`、または `項 比較 項`。比較は `==`、`/=`、`<`、`<=`、`>`、`>=` のどれか
- 項：`原子`、`原子 + 原子`、`原子 - 原子`
- 原子：10 進の非負の整数、規則の引数の名前、`_col`

引数の名前は、同じ名前の束縛が左に見えない位置でだけ引数を指す。
述語が読む引数と、その引数に渡す実引数をたどって、解析の結果に関わる引数を決める。
関わる引数の型は `Int` と書かれていなければならず、関わらない引数の実引数は評価しない。
この形の外の述語を含む文法と、関わる引数にこの形の外の実引数を渡す文法は、解釈できない述語と実引数をすべて位置つきで報告して受け付けない。
解釈できない述語を成功や失敗とみなすことはしない。
`_env` は原子に含まれないので、`%env` の文法は、述語と関わる引数が `_env` を読まないときに限り、環境の値なしで解釈する。

`Peg.Grammar.Interpret` の `interpreterIgnoringPredicates` は、解釈できない述語で文法を拒まずに、その述語を無視する（[ADR 0113](adr/0113-c-library-of-the-grammar-interpreter.md)）。
無視した述語は、`&{ e }` も `!{ e }` も、入力を読まずに成功する。
無視する述語は、文法の全体で一度だけ、不動点として決める。
集合の初めは、左の束縛に隠されていない全ての引数を原子に含めたときに上の形になる述語で、それらが読む引数は上と同じ不動点で求める。
読む引数 (呼び出し元を通して読むものを含む) の型が `Int` でないか、どこかの呼び出しで解釈できない実引数を渡される述語は、集合から除く。
集合が変わらなくなるまでこれを繰り返し、集合に残らなかった述語を無視する。
`_env` を読む述語は無視するので、`%env` の文法もそれでは拒まない。
展開していない雛形と、ほかの文法の誤りは、この設定でも誤りである。
無視した述語の一つずつに、その位置で警告 `the predicate &{ e } is ignored`（否定の述語では `!{ e }`）を出す。警告は位置と文の組ごとに一つにまとめ、位置の順に並べる。
述語を無視した結果は、Haskell の述語で解析した結果と包含の関係に無い。
述語が退ける入力を受けいれることも、正しい入力を誤りにすることもある。たとえば、省略できる要素が、述語なら退ける予約語を名前として読むときである。

`peg-hs parse --interpret --ignore-predicates` は、この設定を使う。
警告は、ほかの診断と同じ形で標準エラーに書き、終了コードを変えない。
`--interpret` の無い `--ignore-predicates` は使い方の誤り（終了コード 2）である。
インタプリタが拒まない文法では、このフラグで出力も終了コードも変わらない。

### 解析の JSON

`peg-hs parse --format json` は、CST、AST、構文の誤りを一つの JSON の値にして標準出力に書く（[ADR 0105](adr/0105-json-output-of-the-parse-command.md)）。
文法で解析した結果を、Haskell 以外の言語の道具（エディタの拡張、別の言語で書いた検査器など）から読むためのものである。
コンパイルの経路と `--interpret` の経路は、`%env` のない、インタプリタが解釈できる文法とどの入力についても、同じ標準出力と終了状態を出す。

解析は、失敗ラベルの有無によらず誤りの回復で行う。
ラベルのない文法では、開始規則が読み終えた後の入力の残りと、開始規則が全体で失敗したときの入力全体が `ERROR` のノードになる（[ADR 0021](adr/0021-error-recovery.md) の回復の規則のない場合と同じ）。
解析する規則は、`--entry` を付けたときはその規則、付けないときは開始規則である。以下では、どちらも開始規則と呼ぶ。
構文の誤りが一つもなければ終了状態 0、一つでもあれば終了状態 1 で終わり、どちらの場合も標準エラーには何も書かない。
文法の誤り、読めないファイル、入力の不正な UTF-8、使い方の誤り、GHC の誤りは、ほかの `--format` と同じく標準エラーと終了状態で知らせ、JSON を書かない。
入力は、どちらの経路でも peg-cli が解析の前に UTF-8 として読み、不正な UTF-8 を `not UTF-8 (at byte n)` と知らせて終了状態 1 で終わる。
入力の先頭のバイト順マークは読み飛ばし、位置は読み飛ばした後の入力について数える。

JSON は、末尾に改行を一つ付けた一行で書く。
最上位は、`cst`、`ast`、`errors` をこの順に持つオブジェクトである。
`cst` は根の要素で、ふつうは開始規則のノード、開始規則が全体で失敗したときは入力全体を持つ `ERROR` のノードである（[ADR 0108](adr/0108-corrections-of-the-json-output-of-adr-0105.md)）。
`ast` は開始規則の値で、構文の誤りがあれば `null` である。
`errors` は構文の誤りの配列で、回復した範囲の開始の順に並び、誤りがなければ空である。

CST の要素（ノードとトークン）は、次のメンバをこの順に持つオブジェクトである。

| メンバ | 値 |
| --- | --- |
| `type` | 要素の種別。規則のノードは `"rule"`、回復のノードは `"error"`、トークンは `"token"` |
| `kind` | 種類の名前。`--format cst` が表示する名前と同じで、規則のノードは規則の名前、回復のノードは `"ERROR"`、`%token` 規則のトークンはその規則の名前、`%token` 規則の外の終端が読んだトークンは `"TEXT"` |
| `label` | 束縛のラベル。束縛のない要素では `null` |
| `range` | 範囲 |
| `children` | ノードだけが持つ。子の配列で、子がなければ空 |
| `text` | トークンだけが持つ。トークンのテキスト |

`type` があるので、`TEXT` や `ERROR` という名前の規則のノードも、トークンと回復のノードから区別できる。
範囲は、`start` と `end` の二つの位置をこの順に持つオブジェクトで、`end` は範囲を含まない最初の位置である。
位置は、`offset`、`line`、`column` をこの順に持つオブジェクトである。
`offset` は UTF-8 のバイトで 0 から数え、`line` は 1 から数えて LF だけで改行し、`column` は 1 からコードポイントを一つずつ数える。
タブも一つと数え、`%tabstop` の影響を受けない。

構文の誤りは、次のメンバをこの順に持つオブジェクトである。

| メンバ | 値 |
| --- | --- |
| `range` | 回復した範囲 |
| `label` | 失敗ラベルの名前。ラベルのない誤りでは `null` |
| `message` | `%message` の文字列。なければ `null` |
| `expected` | 期待した字句の配列。並びは `Expected` の順序の昇順（`renderParseError` と同じ） |
| `rendered` | `renderSyntaxError` が出す一行の文字列 |

期待した字句は、`kind` と `text` をこの順に持つオブジェクトである。
`ExpectedName` は `"name"` と表示名（規則の名前か `%expect` の名前）、`ExpectedLiteral` は `"literal"` と文法に書いたとおりのリテラル（引用符を含む）、`ExpectedClass` は `"class"` と文法に書いたとおりの文字クラス、`ExpectedAny` は `"any"` と `null`、`ExpectedEnd` は `"end"` と `null` になる。

AST は、文法だけから決まる値を出し、Haskell を評価しないと決まらない値を `null` にする。
値の形は、値の型ごとに次のとおりである。
値の型は、[文法の記法](syntax.md#値を持つ式)の値を持つ式の表と、型注釈とアクションのない規則の分類（[ADR 0075](adr/0075-generated-types-for-rules-without-actions.md)）で決まる。

| 値の型 | JSON |
| --- | --- |
| 生成した型（型が決まらず生成する側に倒した規則を含む） | `type`（型の名前）、`constructor`（構築子の名前）、`fields`（引数の配列）をこの順に持つオブジェクト |
| 型を推論する規則の型 | 推論した型の値の形（構築子で包まない） |
| `Text`（`$e`） | 文字列 |
| リスト（`e*`、`e+`） | 配列。要素の数を保ち、各要素はこの表の形 |
| `Maybe`（`e?`） | `Nothing` は `null`、`Just v` は `v` の形 |
| `e ^label`、値をちょうど一つ持つグループ | 内側の値の形 |
| `()` | `null` |
| ほかの型（型注釈を書いた規則、アクションを持つ規則、`%syntax` の文法の規則、雛形の呼び出し） | `null` |

最後の行が、Haskell を評価しないと決まらない値である。
`fields` や配列の中に現れても、その位置を `null` にするだけで、ほかの値は出す。
型注釈の規則のリスト `Foo*` は、要素の数だけ `null` を並べた配列になる。
また、型を推論する規則とグループの値は、選択肢ごとの値の形が違う位置を `null` にする（[ADR 0108](adr/0108-corrections-of-the-json-output-of-adr-0105.md)）。
たとえば、選択肢がテキストキャプチャと `Text` の型注釈の規則の呼び出しである規則の値は、どちらの選択肢で読んでも `null` になる。
コンパイルした値からはどの選択肢が値を作ったかが分からず、インタプリタは型注釈の規則の値を計算しないので、二つの経路が同じ JSON を出すためである。
AST の値の `type` は Haskell の型の名前で、CST の要素の `type`（要素の種別）とは別のものである。
同じく、期待した字句の `kind` は期待の種別で、CST の要素の `kind`（種類の名前）とは別のものである。

文字列は、`"`、`\`、制御文字（U+0000 から U+001F）だけを逃がし、`\n`、`\r`、`\t` は短い形で、ほかの制御文字は `\u00XX` で書く。
ほかの文字は逃がさずに UTF-8 で書く。
JSON の入れ子の深さは制限しないので、深い木は、読み手の JSON のパーサーの深さの制限にかかることがある。

コンパイルの経路は、二つのモジュールを生成してコンパイルする。
CST と誤りには、ほかの `--format` と同じく `%syntax` を加えた文法のモジュールを使う。
AST には、書かれたとおりの文法のモジュールを、`%module` を `peg-hs parse` のビルドが決めた名前に置き換えて使う。
文法が `%syntax` を持つ場合と、解析する規則が型注釈かアクションを持つ場合は、AST のモジュールを作らず、`ast` を `null` にする。
`peg-codegen` の `Options` の二つの選択肢で、二つのモジュールはラベルがなくても回復する入口を持ち、AST のモジュールは生成した型と入口の規則の値を JSON にする関数も持つ。
`peg-hs gen` はこの選択肢を使わず、その出力は変わらない。
実行ファイルは、CST のモジュールの `parseSyntaxRecover` で木と誤りを得て、誤りがなければ AST のモジュールの `parseRecover` の値を JSON にする。
インタプリタの経路は、`interpretValueRecover` で木、誤り、値を得る。
CST と誤りを JSON にする関数と JSON の書き出しは peg-runtime の `Peg.Runtime.Json` にあり、二つの経路が同じ関数を使う。

### 解析の CBOR

`peg-hs parse --format cbor` は、同じ文法と入力で `--format json` が書く値を、一つの CBOR（RFC 8949）のデータ項目にして標準出力に書く（[ADR 0107](adr/0107-cbor-output-of-the-parse-command.md)）。
CBOR は JSON のデータの型を持つバイナリの形式なので、大きな木でも出力が小さく、読み手は数を文字列から読み直さずに得る。
値は[解析の JSON](#解析の-json)と同じで、CBOR はその別の符号（encoding）である。
末尾に改行は付けない。
経路（`--interpret` の有無）、解析のしかた（誤りの回復）、終了状態、標準エラーは、`--format json` と同じである。
`--format json` が JSON を書かない場合（文法の誤り、読めないファイル、入力の不正な UTF-8、使い方の誤り、GHC の誤り）は、`--format cbor` も標準出力に何も書かない。
二つの経路は、`%env` のない、インタプリタが解釈できる文法とどの入力についても、同じバイト列と終了状態を出す。

JSON の値は、次のように CBOR になる。
この表の主の型は RFC 8949 の major type を、単純値は simple value を指す。

| JSON | CBOR |
| --- | --- |
| オブジェクト | 長さを前に書く写像（主の型 5）。鍵は文字列（主の型 3）で、JSON のメンバの順に並ぶ |
| 配列 | 長さを前に書く配列（主の型 4） |
| 文字列 | 長さを前に書く UTF-8 の文字列（主の型 3）。長さはバイトで数える |
| 0 以上の数 `n` | 符号なし整数（主の型 0）。引数は `n` |
| 負の数 `n` | 負の整数（主の型 1）。引数は `-1 - n` |
| `false`、`true` | 単純値 20（`0xf4`）、21（`0xf5`） |
| `null` | 単純値 22（`0xf6`） |

整数と長さの引数は、RFC 8949 の 4.1 節の Preferred Serialization のとおり最も短い形で書く。
写像の鍵は JSON のメンバの順に並べ、RFC 8949 の 4.2.1 節（Core Deterministic Encoding Requirements）が求める符号のバイト列の順には並べない。
そのため、出力は Deterministically Encoded CBOR とは限らない。
並びは決まっているので、同じ値には同じバイト列が出る。
長さを後から決める形、タグ、浮動小数点数、バイト列（主の型 2）、20 から 22 のほかの単純値は使わない。
解析の JSON に `false`、`true`、負の数は現れないが、どの値にも CBOR が決まるよう、表で決めておく。

二つの経路は、`Peg.Runtime.Cbor.Direct.hPutParseResultCbor` で、標準出力の文字エンコーディングを介さず CBOR を順に書き出す（[ADR 0128](adr/0128-stream-cbor-output.md)、[ADR 0144](adr/0144-direct-cbor-encoding-from-green-tree.md)、[ADR 0147](adr/0147-separate-pure-cbor-builder-for-mimoid-entry.md)）。
コンパイル経路では `--format json` と同じ実行ファイルを使い、継承した標準出力へ直接書く。
符号化や書き込みが途中で失敗すると、CBOR のデータ項目の一部が出力先に残ることがある。

`Peg.Runtime.Cbor.Direct` の `hPutCbor :: Handle -> Json -> IO ()` は、`Peg.Runtime.Cbor.renderCbor` と同じバイト列を指定されたハンドルに書き、`hPutParseResultCbor :: Handle -> (SyntaxKind -> Text) -> SyntaxNode -> [SyntaxError] -> Maybe Json -> IO ()` は、中間 `Json` 値を作らず green tree から直接 `renderParseResultCbor` と同じバイト列を書く。
ハンドルのバッファリング設定とクローズは呼び出し側が管理する。
peg-runtime のこれらの関数は符号化処理を共有し、CBOR ライブラリに依存しない。
peg-hs は CBOR を読む機能を持たない。

### AST を作らない解析

`peg-hs parse --interpret --no-ast` は、解析の JSON か CBOR を、構文エラーの有無によらず `ast` を `null` にして書き、AST を作る解析を走らせない（[ADR 0135](adr/0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md)）。
CST と構文エラーだけを読むツールのためである。インタプリタの経路は、これが無いと、木とエラーを作る解析と、AST の値を作る解析とで、入力を 2 回読む。
`--no-ast` を付けると、インタプリタの経路は `interpretRecover` だけで木とエラーを得る。
`cst`、`errors`、終了コード、標準エラーは `--no-ast` が無いときと同じである。したがって出力が `--format json` や `cbor` と違うのは `ast` だけで、それも構文エラーが無いときだけである。
`--interpret` が無いときと、`--format cst` を付けたときか `--format` が無いとき（`--format cst` の CST を書く）には、`--no-ast` は使い方の誤り（終了コード 2）である。
出力は、[libpeghs](#文法のインタプリタの-c-のライブラリ) の形式 `PEGHS_JSON_CST` と `PEGHS_CBOR_CST` の値と同じである。

### 文法の C のライブラリ

`peg-hs ffi [options] GRAMMAR.hpeg -o DIR` は、文法の C のライブラリの Haskell のソースを、ディレクトリ `DIR` に書く。C や Rust のプログラムが、プロセスを起動せずに関数呼び出しで[解析の CBOR](#解析の-cbor)を受け取るためである（[ADR 0111](adr/0111-c-library-of-a-grammar-for-ffi.md)）。
利用者は、そのソースから `ghc -staticlib` で静的ライブラリを作り、リンクする。
文法はライブラリを作るときに決まり、ライブラリは実行時に文法を読まない。
`peg-hs ffi` は `ghc` を動かさない。

このコマンドは、文法を `peg-hs gen` と同じく検査して生成し、次のファイルを書く。

- `DIR/src/<%module のパス>.hs`：`%syntax` を足した文法から、回復つきの入口を持たせて生成したモジュール。`peg-hs parse --format cbor` のコンパイルの経路の一つ目のモジュールと同じである。
- `DIR/src/PegHsFfi/Ast.hs`（モジュール `PegHsFfi.Ast`）：書かれたままの文法から、回復つきの入口と JSON の値（`peg'jsonValue`）を持たせて生成したモジュール。AST を文法から決められるとき、つまり `%syntax` が無く、開始規則に型注釈もアクションも無いときだけ書く。
- `DIR/src/PegHsFfi/Export.hs`（モジュール `PegHsFfi.Export`）：C の入口を `foreign export ccall` で出すモジュール。
- peg-runtime のソース：`DIR/src/Peg/Runtime.hs` と `DIR/src/Peg/Runtime/` の下のファイル。
- `DIR/<prefix>.h`：C のヘッダー。

同じ文法と同じオプションでは、同じファイルを同じ内容で書く。
`DIR` が無ければ作る。すでにあるファイルは上書きし、前の実行で書いた `PegHsFfi/Ast.hs` のようなほかのファイルは残す。
`--prefix NAME` は C の関数名の頭で、`[a-z_][a-z0-9_]*` の名前を取る。ほかの名前と、`-o` が無いことは、使い方の誤り（終了状態 2）である。
`--prefix` を省くと、`%module` の名前を小文字にし、`.` を `_` に変えたもの（`Calc.Parser` なら `calc_parser`）を使う。それが `[a-z_][a-z0-9_]*` に合わないときは、`--prefix` を促す診断を書いて 1 で終わる。
`%env` を持つ文法は誤り（`peg-hs ffi does not support grammars with %env`）である。`%module` が `PegHsFfi`、`Peg.Runtime`、または `PegHsFfi.` か `Peg.Runtime.` で始まる名前の文法も、書くファイルとぶつかるので誤りである。
文法の Haskell が読むモジュールは調べない。
1 か 2 で終わるときは、`DIR` を作らず、`DIR` に何も書かない。書き込みが途中で失敗したときは 1 で終わり、それまでに書いたファイルは残る。

ヘッダーは、GHC のランタイムの `hs_init` と `hs_exit` と、次の二つの関数を宣言する。
`stddef.h` と `stdint.h` だけを読み込み、`HsFFI.h` を読み込まないので、C のプログラムに GHC の include のディレクトリは要らない。
ライブラリは 64 ビットの環境を対象とし、`size_t` を GHC の `CSize` と同じ幅とみなす。

```c
int <prefix>_parse_cbor(const uint8_t *input, size_t len,
                        uint8_t **out, size_t *out_len, size_t *error_offset);
void <prefix>_free(uint8_t *p);
```

`<prefix>_parse_cbor` は、`input[0..len)` を開始規則で解析し、次のどれかの値を返す。

| 値 | 意味 |
| --- | --- |
| 0 | `*out` は `*out_len` バイトの CBOR で、同じ入力に `peg-hs parse --format cbor` が書くバイト列と同じである。構文エラーがあっても 0 を返し、エラーは CBOR の `errors` にある |
| 1 | 入力が UTF-8 でない。`*error_offset` は、最初の不正なバイトの位置で、先頭のバイト順マークの後から 0 で数える。peg-runtime の `decodeInput` が返す誤りの位置の `posOffset` である（[ADR 0093](adr/0093-utf8-bytestring-input.md)） |
| 2 | 引数が誤っている。`input` が NULL で `len` が 0 より大きいか、`out`、`out_len`、`error_offset` のどれかが NULL である。ほかには何もしない |
| 3 | 解析で、同期の Haskell の例外が起きた。解析から結果の写しまでの例外を捕まえる |

0 以外を返すときは、`*out` に NULL、`*out_len` に 0 を書く（`out` と `out_len` が NULL でないとき）。
`input` が NULL で `len` が 0 のときは、空の入力とする。
関数は解析の前に入力を写すので、呼び手は呼び出しの後に入力を解放してよい。
正しい入力では、`peg-hs parse` のコンパイルの経路の主モジュールと同じ式（`parseSyntaxRecover`、エラーが無いときだけの `peg'jsonValue`、`parseResultJson`、`renderCbor`）で値を作り、CBOR を完全に評価してから、`mallocBytes` で確保した領域に写す。
`<prefix>_free` は結果を `free` で解放し、NULL には何もしない。

プログラムは、最初の呼び出しの前に `hs_init(NULL, NULL)` を一度、最後の呼び出しの後に `hs_exit()` を一度呼び、ライブラリを一つのスレッドから呼ぶ。
`hs_init` の前に呼んだときの振る舞いは決めない。
一つのプロセスがリンクするのは、一つの文法のライブラリだけである。どのライブラリも GHC のランタイム、peg-runtime、`PegHsFfi` のモジュールを含み、シンボルがぶつかる。
入口は開始規則だけで、`%entry` の規則は入口にならない。
共有ライブラリ、32 ビットの環境、Windows は確かめておらず、非同期の例外（スタックやヒープが尽きたときなど）で 3 を返すことは保証しない。

[examples/ffi-rust](../examples/ffi-rust) は、`build.rs` でライブラリを Rust のプログラムにリンクする。
リンクには、静的ライブラリのほかに、macOS では `iconv` と `ffi` が、Linux では `gmp`、`m`、`rt`、`dl`、`pthread` が要る。Linux では、GHC のコードが位置独立でないので、実行ファイルを `-no-pie` でリンクする。
CI は Linux で、いくつかの入力について、そのプログラムが `peg-hs parse --format cbor` と同じバイト列を書くことを確かめる。

### 文法のインタプリタの C のライブラリ

libpeghs は、文法のインタプリタを C のライブラリにしたものである。C の関数を呼べる言語（C、Rust、JVM、.NET など）のプログラムが、実行時にソースで渡した文法の結果を、GHC なしで受け取るためである（[ADR 0113](adr/0113-c-library-of-the-grammar-interpreter.md)）。
公開しないパッケージ `peg-clib`（`packages/peg-clib/`）から作り、GitHub の Release で配る。
[文法の C のライブラリ](#文法の-c-のライブラリ)と違い、文法を実行時に読み、一つのプロセスにいくつでも文法を置け、複数のスレッドから同時に呼べ、`%env` の文法も受けいれる。
`peg-hs ffi` は変えない。

ヘッダー `include/peghs.h` は次のものを宣言し、`HsFFI.h` を読み込まない。

```c
typedef struct peghs_grammar peghs_grammar;

enum { PEGHS_JSON = 0, PEGHS_CBOR = 1, PEGHS_JSON_CST = 2, PEGHS_CBOR_CST = 3 };

int peghs_grammar_load(const uint8_t *request, size_t len, peghs_grammar **grammar,
                       uint8_t **diagnostics, size_t *diagnostics_len);
void peghs_grammar_free(peghs_grammar *grammar);
int peghs_parse(const peghs_grammar *grammar, const uint8_t *input, size_t len,
                int format, uint8_t **out, size_t *out_len);
void peghs_free(uint8_t *bytes);
const char *peghs_version(void);
```

どの関数も、`pthread_once` で一度だけ、`-threaded` の GHC の RTS を、RTS のオプション `--install-signal-handlers=no -A64m` で `argv` を渡さずに初期化する。そのため、`SIGINT` などのシグナルのハンドラーは元のままである。
64 MB の割り当て領域は、`peg-hs` の実行ファイルの `-with-rtsopts=-A64m` と揃えたものである。既定の領域では、数百 MB を割り当てる解析で時間の約半分が GC になるので、それを減らす（[ADR 0135](adr/0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md)）。
GC は、GHC の既定であるコピー GC を使う（[ADR 0158](adr/0158-default-libpeghs-to-the-copying-gc.md)）。
環境変数 `GHCRTS` はこのオプションの後に読まれ、上書きできる。たとえば `GHCRTS=-A4m` で領域を小さく戻せる。
`GHCRTS=--nonmoving-gc` で非移動型 GC を選べるが、GHC 9.10.3 でビルドしたライブラリは、この版のランタイムの不具合で永久に止まることがある。
プログラムは `hs_init` と `hs_exit` を呼ばず、RTS は終了しない。

`peghs_grammar_load` は、UTF-8 の JSON のオブジェクト `request` を読む。
wasm の `parse` と同じく、`grammar`（必須、文字列）、`entry`（省略か `null` か文字列）、`imports`（省略か、パスから文字列へのオブジェクト）を読み、ほかの要素は読まない。
文法は、`--ignore-predicates` と同じく、解釈できない述語を無視して読む。
`entry` があれば、開始規則の代わりに `%entry` のその規則から解析する。

`peghs_parse` は、peg-runtime の `decodeInput` と同じく、先頭のバイト順マークを除いて入力を UTF-8 として読む。
結果は、`peg-hs parse --interpret --ignore-predicates --format json`（同じ `--entry` を付ける）が同じ入力に書く一行から末尾の LF を除いたもの、または `--format cbor` が書くバイト列である。
`PEGHS_JSON_CST` と `PEGHS_CBOR_CST` は、それに `--no-ast` を付けたものを返す（[AST を作らない解析](#ast-を作らない解析)）。`ast` は常に `null` で、AST を作る解析は走らない。戻り値、`cst`、`errors` は、同じ入力の `PEGHS_JSON` と `PEGHS_CBOR` のものと同じである。
[ADR 0135](adr/0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md) より前のライブラリは形式 2 と 3 に -1 を返すので、プログラムはそれを見て `PEGHS_JSON` か `PEGHS_CBOR` に戻れる。

| 関数 | 戻り値 | 場合 | 書くもの |
| --- | --- | --- | --- |
| `peghs_grammar_load` | 0 | 文法を読めた | `*grammar` と、`*diagnostics`（無視した述語の警告の JSON の配列。空でもよい） |
| `peghs_grammar_load` | 1 | 文法に誤りがある。`entry` が `%entry` に無い | `*diagnostics`（誤りの JSON の配列。wasm の `parse` に同じ文法と `entry` と `imports` と `"predicates": "ignore"` を渡した応答の `diagnostics` と同じ） |
| `peghs_grammar_load` | 2 | `request` が UTF-8 の JSON のオブジェクトでない。要素が無いか型が違う | `*diagnostics`（`{"error": 理由}`） |
| `peghs_parse` | 0 | 構文エラーが無い | `*out` |
| `peghs_parse` | 1 | 構文エラーがある | `*out` |
| `peghs_parse` | 2 | 入力が UTF-8 でない | `*out`（`decodeInput` の誤りの位置を持つ `{"error":"invalid UTF-8","offset":o,"line":l,"column":c}` の JSON か CBOR） |
| どちらも | -1 | 引数が不正 | なし |
| どちらも | -2 | Haskell の例外 | なし |

2 の理由は、`the request is not UTF-8`、`the request is not JSON`、`the request has no grammar`、`grammar is not a string`、`entry is not a string or null`、`imports is not an object of strings` のどれかである。
引数が不正なのは、`grammar`、`out`、`out_len`、`diagnostics`、`diagnostics_len` のどれかが NULL のとき、長さが 0 でないのに `request` か `input` が NULL のとき、`format` が 0 から 3 のどれでもないときである。
NULL で長さ 0 の `request` は空の要求として 2 を返し、NULL で長さ 0 の `input` は空の入力である。
書いた領域にはその長さも書く。領域は NUL で終わらず、戻り値にかかわらず `peghs_free` で放す。
`peghs_free(NULL)` と `peghs_grammar_free(NULL)` は何もしない。
結果は評価し切ってから返す。メモリーを使い切って RTS がプロセスを止める場合は扱わない。
`peghs_version` は、`peg-hs --version` と同じ版を `peghs <版>` の形で、NUL で終わる文字列として返す。返した文字列は放さない。
一つの文法を、いくつのスレッドから同時に `peghs_parse` に渡してもよく、一つのプロセスにいくつの文法を読み込んでもよい。ほかのスレッドが解析に使っている最中の文法を放したときの振る舞いは決めない。

アーカイブ `libpeghs-<版>-<platform>.tar.gz`（`x86_64-linux` と `aarch64-macos`）は、`scripts/build-peghs.sh` が作る次のものを、ディレクトリ `libpeghs-<版>-<platform>/` に持つ。

- `include/peghs.h`
- `lib/libpeghs.a`：`-staticlib -threaded` で作った静的ライブラリ。
- `lib/shared/`：`-shared -dynamic -threaded` で作った `libpeghs.so`（macOS では `libpeghs.dylib`）と、それが読み込む GHC とパッケージの `libHS*` の共有ライブラリの全て。どれもほかのものを自分の置かれたディレクトリ（Linux では `$ORIGIN`、macOS では `@loader_path`）で探すので、ディレクトリを丸ごと使う。
- `LICENSE` と `README.md`、ライブラリに含むパッケージのライセンスを置く `licenses/`。

ライブラリに含むパッケージは、`peg-clib` の `build-depends`（`base`、`bytestring`、`text`、`containers`、`peg-runtime`、`peg-grammar`、`peg-lsp`）から辿れるものだけである。
OS の C のライブラリ（Linux の `libgmp` と `libffi` を含む）は含まない。
静的ライブラリのリンクには、Linux では `gmp`、`ffi`、`m`、`rt`、`dl`、`pthread` と `-no-pie` が、macOS では `iconv` と `ffi` が要る。
GHC で作ったプログラムと、RTS を含むほかのライブラリ（`peg-hs ffi` で作ったものを含む）を持つプロセスでは、RTS のシンボルがぶつかるので libpeghs を使えない。Haskell のプログラムは `Peg.Grammar.Interpret` を直接使う。
Windows、musl、`wasm32` のものは作らない。

CI は、Linux と macOS で二つのライブラリを作り、それぞれで `packages/peg-clib/test/` の C のプログラムを動かす（`scripts/test-peghs.sh`）。
その結果を、`packages/peg-codegen/test/fixtures/` の文法、`packages/peg-codegen/test/random/Differential.txt` の 50 の入口、`packages/peg-clib/test/inputs/` の入力で、`peg-hs parse --interpret --ignore-predicates` の結果と比べる。
同じ文法と入力で、`PEGHS_JSON_CST` と `PEGHS_CBOR_CST` を、`PEGHS_JSON` と `PEGHS_CBOR` とも、`peg-hs parse --interpret --ignore-predicates --no-ast` とも比べる。
境界の入力、不正な引数、最初の呼び出しを同時にする 8 つのスレッド、スタックが 256 KiB のスレッドでの 100,000 段の入れ子の入力、`SIGINT` のハンドラー、`GHCRTS` が無いときの 64 MiB の割り当て領域とコピー GC、`GHCRTS` で選んだ領域と GC、最初の呼び出しの前にホストが起動した RTS も確かめる。
結果は `packages/peg-clib/test/expected/` に置き、wasm のテストは、`"predicates": "ignore"` の `parse` をそれと比べる。
[examples/peghs-c](../examples/peghs-c) は、C のプログラムを静的ライブラリとも動的ライブラリともリンクし、`lib/shared/` の写しから動かす。
Linux では、TOML と CommonMark の適合性テストの正しい入力の全てで `peghs_parse` が 0 か 1 を返し、Lua の 34 の入力の全てで 0 を返すことを確かめる。Lua の文法は、警告なしで読める（`scripts/conformance-peghs.sh`、[ADR 0114](adr/0114-conformance-of-six-languages-with-the-interpreter.md)）。

### mimoid でコンパイルしたパーサー

生成したパーサーは、musl や `wasm32` などに出力するコンパイラのバックエンド [mimoid](https://github.com/tett23/mimoid) でコンパイルできる。プログラムは、GHC の実行時システムなしで文法のパーサーを使える（[ADR 0136](adr/0136-compile-generated-parsers-with-mimoid.md)）。
この経路は、`%syntax` とラベルを持つ文法、つまり `peg-hs gen` が `parseSyntaxRecover` を定義する文法に限る（[ADR 0137](adr/0137-name-kinds-and-limit-the-mimoid-entry-to-grammars-with-labels.md)）。

このパーサーの入口は `Peg.Runtime.Entry` の `parseCborCst` で、文法によらない。

```haskell
parseCborCst
  :: (Text -> (SyntaxNode, [SyntaxError]))  -- parseSyntaxRecover of the generated module
  -> (SyntaxKind -> Text)                   -- nameOfSyntaxKind of the generated module
  -> ByteString                             -- the input, in UTF-8
  -> (Int, ByteString)
```

`parseCborCst` は、同じ入力に対する [libpeghs](#文法のインタプリタの-c-のライブラリ) の `PEGHS_CBOR_CST` の符号とバイト列を返す。構文エラーが無ければ 0、あれば 1、UTF-8 でない入力には 2 とエラーの値を返す。
先頭のバイト順マークは読み飛ばす。
正常な UTF-8 入力では `Peg.Runtime.Cbor.Direct.renderParseResultCbor`（`ast` 引数は `Nothing`）で CST と構文エラーを符号化し、不正な UTF-8 入力ではパースを行わずに `Peg.Runtime.Cbor.renderInvalidUtf8ErrorCbor` でエラーを符号化する（[ADR 0153](adr/0153-switch-entry-to-direct-cbor-and-bump-mimoid.md)）。
`Peg.Runtime.Cbor` は引き続き純粋モジュールのまま残り、`Foreign.*` などの禁止モジュールを `import` せずに `renderCbor`、`renderParseResultCborPure`、および `renderInvalidUtf8ErrorCbor` を公開する（[ADR 0147](adr/0147-separate-pure-cbor-builder-for-mimoid-entry.md)、[ADR 0152](adr/0152-encode-pure-cbor-directly-from-green-tree.md)）。
`scripts/gen-entry-binding.sh GENERATED.hs` は、生成したモジュールの束縛のモジュール `PegHsEntry` を書く。その `peghs_parse_cbor_cst :: ByteString -> (Int, ByteString)` は、生成したモジュールの二つの関数を `parseCborCst` に渡す。

`scripts/build-mimoid-parser.sh GRAMMAR.hpeg OUT.mcor` は、文法のモジュール（`parseSyntaxRecover` と `nameOfSyntaxKind` だけを持つ）と束縛のモジュールを作り、`Peg/Runtime/Cbor/Direct.hs` を含む `packages/peg-runtime/src` 配下の全 `.hs` モジュールとともに `mimoid-hs --emit mcor` で一つの MCOR にする（[ADR 0153](adr/0153-switch-entry-to-direct-cbor-and-bump-mimoid.md)）。
MCOR は、ターゲットによらない mimoid の中間表現である。
使う `mimoid-hs` は `MIMOID_HS` で指定し、スクリプトが受け付ける一つの版の mimoid のものでなければならない。
その版のコミットは `scripts/build-mimoid-parser.sh --mimoid-rev` が出し、現在は `1a5382d5de3ea2524eae9316a2e36bf46745b841` である（[ADR 0155](adr/0155-bump-mimoid-pin-to-1a5382d.md)）。
同じ文法と同じ版からは、同じバイト列ができる。

CI は、`packages/peg-codegen/test/fixtures/` と `packages/peg-clib/test/grammars/` の文法のうち `%syntax` とラベルを持つものそれぞれで `parseCborCst` を GHC でコンパイルする。`packages/peg-clib/test/inputs/` の入力で、符号とバイト列が `peg-hs parse --interpret --ignore-predicates --no-ast --format cbor` と同じであり、UTF-8 でない入力では libpeghs と同じであることを確かめる（`scripts/test-entry-parity.sh`）。
`mimoid-parser` のジョブは、受け付ける版の `mimoid-hs` を作り、これらの文法と Emet の文法の MCOR を作る。
2 回作ったものが同じバイト列であることを確かめ（`scripts/test-mimoid-reproducible.sh`）、`Peg/Runtime/Cbor/Direct.hs` を含めて mimoid でコンパイルしたパーサーを同じ方法で libpeghs と比べる（`scripts/test-entry-parity.sh --mimoid`）。
このジョブは結果を報告するだけで、プルリクエストを止めない。

### 文法ファイルの道具

文法ファイルを書くための道具を、`peg-hs` のコマンドとエディタの支援として持つ。
コマンドは `peg-hs <command>` の形のサブコマンドであり（[ADR 0037](adr/0037-cli-subcommands.md)）、次の九つがある。

- **生成** `peg-hs gen`：文法から Haskell のモジュールを生成する（[ADR 0002](adr/0002-standalone-code-generator.md)）。`--target rust`（Phase 1 MVP、[ADR 0154](adr/0154-arena-backed-c-or-rust-codegen.md)）を指定すると、代わりに自己完結し `std` のみに依存する `#![forbid(unsafe_code)]` のインデックス方式アリーナ Rust パーサーモジュール（既定の出力拡張子は `.rs`）を生成する。生成コードは再利用可能な `ParserArena::reset`、packrat メモ化、エラー回復、および `PEGHS_CBOR_CST` に一致する直接 CBOR 出力（`ast: null`、終了コード `0`、`1`、`2`）を含む。Phase 1 の `--target rust` は、引数付き規則を拒否し、`--ignore-predicates` がない限り述語（`EPred`）も拒否する。`--ignore-predicates` は `--target rust` 指定時のみ有効である（それ以外は終了コード 2）。既定の Haskell 生成は変わらない。
- **整形** `peg-hs fmt`：空白と改行だけを書き換え、文法を一つに固定した流儀に揃える。流儀の議論をなくすため、設定と整形を止める指示は持たない。整形の前後で文法の意味が変わらないことを、整形の結果を解析し直して確かめる。`--check` は書き換えずに差の有無だけを調べる（[ADR 0032](adr/0032-grammar-formatter.md)）
- **lint** `peg-hs lint`：到達しない選択肢、効果のないラベル、使われない束縛のように、文法の意味から必ず問題だと言えるものだけを警告する。偽陽性がないので、利用者は規則を加えられず、警告を抑制できない。警告は文法を直せば消える（[ADR 0033](adr/0033-grammar-linter.md)）。警告に従って直しても、受理する入力と誤りの位置は変わらない。リテラルの接頭辞の警告に従って選択肢を消すと、決して成功しない字句が誤りの文言の期待したものから消える（[ADR 0049](adr/0049-lint-false-positive-test-and-expected-sets.md)）。警告とは別に、直さなくても誤りではないが直せば簡潔になる書き方に info を出す。info は `--verbose` を付けたときだけ `info:` と書き分けて表示し、終了状態を変えない。規則は、型注釈が `()` の規則の省略できる `{ () }` を知らせる `omittable-unit-action` 、束縛した値をそのまま返すアクション（`e:Expr { e }`）を束縛ごと省けることを知らせる `omittable-identity-action`、省ける型注釈 `A :: ()` を知らせる `omittable-unit-annotation` である。`omittable-identity-action` は、構文木の取り出し関数を変えないよう、`%syntax` の文法には出さない。言語サーバーは info を重大度 Hint の診断として報告する（[ADR 0063](adr/0063-omit-unit-actions.md)、[ADR 0065](adr/0065-omittable-identity-actions.md)、[ADR 0066](adr/0066-omit-unit-type-annotations.md)、[ADR 0067](adr/0067-lint-info-with-verbose.md)）
- **ラベルの挿入** `peg-hs label`：ラベルの安全性の検査が安全と示せる位置を探し、そこに `^規則名_対象` の形のラベルを挿入する。候補は、逐次の中で必ず入力を読む要素より後にある要素であり、候補ごとに仮のラベルを置いて検査し、安全と判定したものだけを残す。挿入したラベルは受理する言語を変えない。残した候補のラベルをすべて置いた文法を `peg-hs gen` と同じ検査にかけ、警告された挿入のラベルを候補から外して、挿入のラベルが一つも警告されなくなるまで繰り返す。もとからあったラベルの警告はそのまま残す。そのため、挿入したラベルに `peg-hs gen` は警告しない。候補の判定も挿入した後の検査も、ほかのラベルを外した文法の上で行うので、この検査で外れるラベルはないはずである。検査は、判定の見落としに備えて残している（[ADR 0087](adr/0087-other-labels-do-not-change-the-label-check.md)）。言語サーバーのラベルの挿入も同じ結果になる（[ADR 0086](adr/0086-inserted-labels-pass-the-label-check.md)）。回復の規則を持つラベルの内側と、そこから呼ぶ規則には挿入しない。`peg-hs lint` が `duplicate-alternative` と警告する、同じ規則のほかの選択肢と同じ選択肢には、前のものにも後のものにも挿入しない。挿入すると重複への警告が消えるためである（[ADR 0094](adr/0094-fixes-of-recovered-labels-duplicate-alternatives-and-incremental-quotes.md)）。既定では一覧を書くだけで、`--write` でファイルを書き換える。回復の規則と `%recover` は書かない（[ADR 0054](adr/0054-automatic-label-insertion.md)）
- **解析の表示** `peg-hs parse`：文法で入力を解析し、AST（アクションの値）と CST を表示する。文法を書きながら、生成したパーサーが入力をどう読むかを確かめるためのものである。生成したパーサーを、`PATH` にある GHC（9.10 から 9.14）でコンパイルして実行する。`%env` を宣言した文法は、環境の値を渡せないので扱わない（[ADR 0036](adr/0036-parse-command.md)、[ADR 0045](adr/0045-fixes-before-v0-1-0.md)）。コンパイルの作業ディレクトリは、一時ディレクトリの下に乱数の名前で、`mkdir` 一回で作る。POSIX では権限を作るときに 0700 とする。名前がすでにある場合（ディレクトリ、ファイル、リンクのどれでも）は、それを使わずに別の名前で作り直し、100 回作れなければ誤りで終わる。作業ディレクトリは、コンパイルの成否と例外によらず消す。コンパイルしたパーサーのキャッシュのディレクトリは、利用者のキャッシュのディレクトリの下にあり、所有者だけが書けることを前提とする。ほかの利用者が書けるキャッシュのディレクトリでは、置かれた実行ファイルを `parse` が実行してしまう（[ADR 0077](adr/0077-fixes-of-the-security-audit.md)）。コンパイルは、作業ディレクトリ、`--ghc-arg` の `-i` で渡したディレクトリ、パッケージだけからモジュールを探し、現在のディレクトリを探さない。現在のディレクトリのモジュールを使うときは、`--ghc-arg -i.` を渡す。`--ghc-arg -i` の相対のパスは、peg-hs を実行したディレクトリから解決する。この決まりより前にキャッシュしたパーサーは使わず、コンパイルし直す（[ADR 0157](adr/0157-isolate-ghc-import-path-of-parse.md)）。`--format json` は、CST、AST、構文の誤りを一つの JSON の値にして書く。その形と二つの経路の一致は[解析の JSON](#解析の-json)のとおりである（[ADR 0105](adr/0105-json-output-of-the-parse-command.md)）。`--format cbor` は、同じ値を一つの CBOR のデータ項目にして書く。その形は[解析の CBOR](#解析の-cbor)のとおりである（[ADR 0107](adr/0107-cbor-output-of-the-parse-command.md)）。`--interpret` を付けると、コンパイルせずに文法のインタプリタで解析し、CST を表示する。`ghc` を探さず、キャッシュのディレクトリも作らない。標準出力、標準エラー出力、終了状態は、同じ文法と入力での `--format cst` と一致し、`--format json` か `--format cbor` を付けたときは `--interpret` のない同じ `--format` と一致する。`--format` の既定は `cst` で、`--format json` と `--format cbor` も使える。`--format ast` と `--format all`、`--ghc-arg` は使い方の誤りとする。`--entry` は `%entry` の規則に限る。解釈できない文法は、インタプリタの誤りを位置つきで報告し、`--interpret` を外せばコンパイルして解析できることを添えて終了状態 1 で終わる。`%env` の文法は、インタプリタが解釈できるときだけ `--interpret` で扱う。文法が解釈できても、`--interpret` を付けなければインタプリタは使わない（[ADR 0090](adr/0090-grammar-interpreter-without-ghc.md)）。`gen`、`parse`、`test` は、文法が取り込むライブラリを読んで使う。コンパイルしたパーサーのキャッシュの鍵は、文法のテキストに加えて、ライブラリのパスとテキストを `%import` の順に含む（[ADR 0092](adr/0092-import-rules-from-other-grammars.md)）
- **例の試験** `peg-hs test`：文法の入力の例を解析して、結果を期待と比べる。文法の作者が、文法を直した後も前の入力を同じく受理するか、拒否するかを確かめるためのものである。`NAME.hpeg` の例は隣のディレクトリ `NAME.cases` に置き、一つの例を入力 `X.in` と期待 `X.cst` か `X.err` の二つのファイルとする。入力はエスケープも区切りもないそのままのバイト列で、終わりの改行も入力の一部とし、UTF-8 で読んで先頭のバイト順マークを読み飛ばす。`X.cst` は受理と `peg-hs parse --format cst` の形の構文木を、`X.err` は拒否と `renderParseError` の形の一行の誤りを期待する。空の `X.err` は拒否したことだけを確かめ、位置と期待した字句を比べない。期待のファイルの終わりの改行の有無は比べない。`NAME.cases/RULE` の例は `%entry` の規則 `RULE` で解析する。期待の両方がある入力、入力のない期待、`%entry` にない名前のディレクトリ、二段目のディレクトリは誤りとし、ほかの拡張子のファイルは無視する。例の置き場所を選ぶオプションは持たない。文法の選び方は `fmt` と `lint` と同じで、探して見つけた文法のうち `NAME.cases` のないものは飛ばし、名指しした文法に `NAME.cases` がなければ誤りとする。通った例は表示せず、通らない例を標準出力に書き、最後に `3 passed, 1 failed` の形で例の数を書く。通らない例か期待のない例があれば終了状態 1 で終わる。`--accept` は、比べる代わりに結果で期待のファイルを書き、もう一方の期待を消す。拒否した例の空の `X.err` は空のまま残し、結果と一致するファイルは書き直さない。例はインタプリタで GHC を使わずに解析し、インタプリタが扱えない文法は `peg-hs parse` と同じくコンパイルして解析する。どちらで解析するかは文法だけで決まり、`ghc` の有無で変えない。`%env` の文法は、インタプリタが扱える場合だけ試し、それ以外は誤りとする。AST と回復するモードの結果は比べない（[ADR 0091](adr/0091-grammar-test-command.md)）
- **ライブラリの扱い**：`peg-hs lint` は、根の文法を取り込みを解決した上で検査して根の文法の中の警告と info だけを報告し、ライブラリは単独で検査してその中の警告と info を報告する。ディレクトリを探索しても、ライブラリの警告は一度だけ出る。`peg-hs fmt` はファイルごとに整形し、取り込みを解決しない。`peg-hs label` は取り込みを解決した文法の上で候補を判定し、根の文法の規則にだけラベルを挿入して、ライブラリのファイルを書き換えない（[ADR 0092](adr/0092-import-rules-from-other-grammars.md)）
- **言語サーバー** `peg-hs lsp`：LSP（Language Server Protocol）の言語サーバーを標準入出力で起動する。診断、整形、semantic tokens、定義への移動、参照の検索、ホバー、文書の記号を提供する。コードアクションとして、`peg-hs label` と同じラベルを一つずつ、またはまとめて挿入する「ラベルを付ける」と、回復の規則を持たないラベルに `%recover` と回復の規則の雛形を加える「`%recover` を加える」を出す（[ADR 0054](adr/0054-automatic-label-insertion.md)）。型を生成する規則の `@名前` のない選択肢に、既定の構築子の名前を書き出すコードアクションも出す。ホバーは、型を推論する規則に推論した型を、型を生成する規則に生成した型の宣言を、`@名前` に構築子の型を示し、`()` は `()` の規則にだけ示す（[ADR 0075](adr/0075-generated-types-for-rules-without-actions.md)）。編集の途中の誤りを含む文書でも、回復した構文木をもとに働く（[ADR 0035](adr/0035-language-server.md)）。打鍵が検査より速く、変更の通知が続けて届いたときは、届いた通知をすべて読んでから、変更のあった文書ごとに最後の版だけを検査して診断を送る。途中の版の診断は送らない。メッセージは届いた順に処理し、要求にはその時点の最新の版で答える。同じ版の概要と診断は一度だけ計算する（[ADR 0070](adr/0070-faster-checks-in-the-language-server.md)）。文書の同期は変更の部分だけを受け取る形（`TextDocumentSyncKind.Incremental`）で、変更の範囲は言語サーバーの位置の単位（UTF-16 か UTF-8）で解釈する。版ごとの構文解析は、文書を最上位の要素の断片に区切り、前の版から変わっていない断片の結果を使い回す。結果は文書全体を一度に解析した結果と同じで、構文の誤りがある版の診断は全体の解析から求める。目安は、Golem の大きさの文法で、1 回の編集の診断と、編集の後の semantic tokens の要求がそれぞれ 16 ms 以内である（[ADR 0071](adr/0071-incremental-parsing-in-the-language-server.md)）。16 ms は、60 FPS の 1 フレームを近似した値である（[ADR 0103](adr/0103-performance-budgets-as-an-exception-to-adr-0007.md)）。予算は、各操作について、Memo と Golem の文法で先頭、中ほど、末尾を編集した 6 ケースの中央値の最大が 16 ms 以下であることとして [`docs/budgets.md`](budgets.md) に置き、プルリクエストの CI の計測で判定する（[ADR 0102](adr/0102-judge-performance-budgets-in-ci.md)）。メッセージの大きさには上限がある。ヘッダーは、終わりの空行を含めて 64 KiB（65536 バイト）まで、本文（`Content-Length`）は 64 MiB（67108864 バイト）までとする。届ききらないメッセージのために溜めるバイト数は、この二つの和を超えない。ヘッダーの終わりが 64 KiB の中に見つからないとき、または `Content-Length` が 64 MiB を超えるとき、言語サーバーは標準エラー出力に理由を書き、終了状態 1 で終わる。次のメッセージがどこから始まるかがわからないので、読み飛ばして続けることはしない（[ADR 0077](adr/0077-fixes-of-the-security-audit.md)）。本文の JSON は、文字列の外の `[` と `{` の入れ子が 256 段を超えるとき、解析する前に線形の走査で拒み、JSON でない本文と同じく `-32700` の誤りで応えて次のメッセージに進む。入れ子の深さが上限を超える文法を開くと、その誤りを診断として返し、整形の要求には空の編集で応える（[ADR 0080](adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)）。言語サーバーが読むファイルは、`file://` の URI の文法が取り込むライブラリだけである。根の文法のディレクトリの下の、パスの字句の検査を通った `.hpeg` を、リンクを辿らずに読む。読むのは純粋な状態機械の外の入出力の部分で、開いている文書のライブラリはそのテキストを使い、ディスクから読まない。ほかの URI（`untitled:` など）の文法の `%import` は `imports need a file: save the grammar first` の誤りにする。根の文法の診断のうち位置がライブラリにあるものは、`%import` の行に `lex/Ident.hpeg:3:5: 文言` の形で出し、開いているライブラリには単独の検査の診断を出す。文言の中で別のファイルを指す位置にはファイル名を付ける。根の文法は URI の最後の部分をパーセント復号して名指す（[ADR 0096](adr/0096-file-names-of-positions-in-messages.md)）。開いているライブラリが変わると、それを取り込む開いている文法も検査し直す。開いていないライブラリのディスクの上の変更は、文法を開き直すか編集するまで反映しない。取り込んだ規則の参照から、ライブラリの定義へ移動でき、ホバーは取り込んだ規則にも推論した型と生成した型を示す（[ADR 0092](adr/0092-import-rules-from-other-grammars.md)）
- **C のライブラリ** `peg-hs ffi`：C と Rust のプログラムのために、文法の C のライブラリの Haskell のソースと C のヘッダーを書く。[文法の C のライブラリ](#文法の-c-のライブラリ)を参照（[ADR 0111](adr/0111-c-library-of-a-grammar-for-ffi.md)）
- **ヘルプ** `peg-hs help`：コマンドの一覧を、`peg-hs help COMMAND` でそのコマンドの説明を表示する

`peg-hs` の実行ファイルは `-threaded -rtsopts` と `"-with-rtsopts=-A64m"` でビルドし、既定ではコピー GC を使う。
`+RTS --nonmoving-gc -RTS` または `GHCRTS=--nonmoving-gc` で、非移動型 GC を選べる（[ADR 0146](adr/0146-reduce-stw-gc-pauses.md)）。
GHC 9.10.3 でビルドした実行ファイルでこれを選ぶと、`peg-hs lsp` を含むどのコマンドも、この版のランタイムの不具合で永久に止まることがある（[ADR 0158](adr/0158-default-libpeghs-to-the-copying-gc.md)）。

`fmt` と `lint` は、ファイルを指定しなければ、現在のディレクトリから再帰的にたどったすべての `.hpeg` ファイルを対象にする。
文法ファイルの拡張子は `.hpeg` である。以前の拡張子 `.peg` はほかの PEG の道具と重なるので探索では探さないが、ファイルを直接渡せば拡張子によらず扱う。エディタの言語の名前も `hpeg` とする（[ADR 0050](adr/0050-hpeg-extension.md)）。
名前が `.` で始まるディレクトリと `dist-newstyle` はたどらない（[ADR 0032](adr/0032-grammar-formatter.md)）。
探索は、ファイルへのものもディレクトリへのものも、シンボリックリンクをたどらずに黙って飛ばす。探索は始めたディレクトリの中だけを見て、循環するリンクがあっても終わる。引数で名指ししたファイルは、リンクでもリンクの先を読み書きする。名指ししたディレクトリは、リンクでもその先を探索の始まりとするが、その中のリンクはたどらない（[ADR 0077](adr/0077-fixes-of-the-security-audit.md)）。

すべてのコマンドは、次の約束に従う（[ADR 0037](adr/0037-cli-subcommands.md)、[ADR 0045](adr/0045-fixes-before-v0-1-0.md)、[ADR 0046](adr/0046-docs-cli-and-ci-before-v0-1-0.md)）。

- **出力の先**：結果は標準出力に、誤りと警告は標準エラー出力に書く。文法の誤りは `ファイル:行:桁: error: 文言` の形で、警告は `ファイル:行:桁: warning: 文言` の形で書く
- **終了状態**：成功は 0、検査で問題が見つかった場合（文法の誤り、lint の警告、`fmt --check` の差、`parse` の解析の失敗、`test` の通らない例、ファイルの読み書きの失敗、`ffi` が扱わない文法、`[a-z_][a-z0-9_]*` に合わない `ffi` の既定の prefix）は 1、使い方の誤り（未知のコマンドとオプション、引数の不足、`ffi` の `--prefix` のような形の誤ったオプションの値）は 2 とする
- **文字コード**：文法、入力、生成モジュールのファイルは、ロケールによらず UTF-8 で読み書きする。先頭のバイト順マーク（BOM）は読み飛ばす。文法と生成モジュールはソースコードなので、文字コードを選ぶオプションは持たない
- **ファイルの誤り**：読めない、書けないファイルは、`peg-hs: cannot read FILE: no such file` のように、どのファイルの読み込みと書き込みのどちらが、なぜ失敗したかを一行で報告し、直し方の手がかりを添える。`fmt` と `lint` は、読めないファイルを報告して残りのファイルを続ける
- **オプション**：値を取るオプションは `--name value` と `--name=value` の両方の形を受け付ける
- **ヘルプと誤りの文言**：各コマンドのヘルプは、使い方、説明、オプション、例の順に書き、例を一つ以上含む。使い方の誤りには `peg-hs help COMMAND` の案内を添える。知らないコマンドが既知のコマンドに近い綴りなら、候補を示す

エディタでは、言語サーバー、lint、整形、シンタックスハイライトの四つがそろう。
整形の流儀は一つに固定しているので、保存のたびに整形するのを既定とする（[ADR 0069](adr/0069-richer-highlighting-and-format-on-save.md)）。
エディタの支援として、リポジトリの `editors/` に次のものを置く。

- **ハイライトの指定**：`%highlight` は規則の種類を文法に記録する。文法を読むときに、種類と規則の名前を確かめ、同じ規則の重複を検出する。ハイライト用の取り込みは別に解決するので、取り込んだ規則への指定は生成するパーサーに影響しない（[ADR 0124](adr/0124-generate-highlighting-definitions.md)）
- **ハイライトの生成**。 `peg-hs highlight --format ranges --input FILE` は、UTF-8 のバイト位置と種類を出す。候補を定義順に試し、アクションと束縛を除き、意味の述語を近似する。ラベル付き失敗では候補の照合を打ち切り、次の候補へ進む。`--format textmate` は、TextMate の文法を生成する。行をまたぐ読み取りがありうる語、空の範囲に当たりうる規則、ラベル付き失敗を外すと挙動が変わりうる規則は診断を出す一方、失敗が確定する枝、単一行の囲み、後続が成立しえない位置のラベル、入れ子の区切りと文字列・文字リテラルを持つ埋め込みは変換を許す。推測した規則を変換できない場合は警告を出して除外する。囲みの閉じがまだなければ、TextMate は文書の末尾まで色を付けることがある。`--format tree-sitter` は、字句の水準の tree-sitter の文法をディレクトリ (既定は `tree-sitter-NAME/`) に書く。中身は `grammar.js`、外部のスキャナーの `src/scanner.c`、`queries/highlights.scm`、`queries/injections.scm`、`tree-sitter.json` である。スキャナーは `--format ranges` と同じ意味で規則を照合するので、TextMate に変換できない規則も出力する。種類ごとにノードを作り、入れ子の範囲は入れ子のノードにし、`embed` の規則の中身はその言語として埋め込む。peg-hs は `src/parser.c` を書かないので、そのディレクトリで `tree-sitter generate` を動かす。`editors/` の `.hpeg` 用エディタ文法は `packages/peg-grammar/grammar/Peg.hpeg` から生成している。[ADR 0124](adr/0124-generate-highlighting-definitions.md)、[ADR 0130](adr/0130-limit-textmate-equivalence-to-supported-inputs.md)、[ADR 0143](adr/0143-extend-highlighting-for-self-hosted-grammar.md) を参照。
- **シンタックスハイライト**：TextMate と tree-sitter の文法。`%import` の引数はパスとして区別し、tree-sitter では `@string.special.path`、TextMate では `string.other.path.hpeg` とする（[ADR 0092](adr/0092-import-rules-from-other-grammars.md)）。アクションや verbatim ブロックの中の Haskell の断片は、Haskell の文法に任せて色を付ける（[ADR 0034](adr/0034-syntax-highlighting.md)）。tree-sitter の文法は、verbatim ブロックの中身を `peg-hs gen` と同じ境界で読む（[ADR 0045](adr/0045-fixes-before-v0-1-0.md)）。括弧、アクションと verbatim ブロックの区切り、束縛の `:`、雛形の引数の `,`、ラベルの `^` にも色を付け、指示の引数は、規則の名前、ラベル、モジュールの名前、言語拡張の名前を区別する。capture の名前は nvim-treesitter と Helix の慣用に合わせる（[ADR 0069](adr/0069-richer-highlighting-and-format-on-save.md)）。構築子の名前（`@名前`）と `%deriving` のクラスの名前も区別する。tree-sitter では構築子の名前を `@constructor`、クラスを `@type`、`@` を `@punctuation.special` とし、TextMate では VS Code の Haskell の文法の構築子とクラスの scope（`constant.other`、`storage.type`）に合わせる（[ADR 0075](adr/0075-generated-types-for-rules-without-actions.md)）
- **折り畳み、字下げ、名前の定義と参照**：tree-sitter の問い合わせ。型注釈と定義をまとめた規則、verbatim ブロック、複数行のアクションを畳み、続きの選択肢の行を定義の `<-` の桁に字下げする。規則の定義と参照、束縛を名前の定義と参照とする（[ADR 0069](adr/0069-richer-highlighting-and-format-on-save.md)）
- **semantic tokens**：言語サーバーが、規則、束縛、ラベルなどの種類を返す（[ADR 0035](adr/0035-language-server.md)）。指示の引数の規則の名前は `function`、ラベルは `decorator`、`%module` の引数は `namespace` とし、括弧や区切りには返さない（[ADR 0069](adr/0069-richer-highlighting-and-format-on-save.md)）。構築子の名前は `enumMember`、`%deriving` のクラスの名前は `type` とする（[ADR 0075](adr/0075-generated-types-for-rules-without-actions.md)）
- **VS Code の拡張機能**：TextMate の文法と言語サーバーの起動を含み、言語 `hpeg` の保存時の整形（`editor.formatOnSave`）を既定で有効にする。リポジトリから入れる（[ADR 0034](adr/0034-syntax-highlighting.md)、[ADR 0035](adr/0035-language-server.md)、[ADR 0069](adr/0069-richer-highlighting-and-format-on-save.md)）。vscode-languageclient が依存する minimatch は、既知の DoS を直した 11.0.1 以上に npm の `overrides` で上書きする。minimatch 11 が削った `makeRe()` は、言語サーバーが glob のパターンを送る機能（ファイル操作、診断のフィルター、ノートブックの文書）でだけ呼ばれ、peg-hs の言語サーバーはこれらを宣言しない（[ADR 0077](adr/0077-fixes-of-the-security-audit.md)）。言語サーバーの実行ファイルを指す設定 `peg-hs.path` は scope を `machine` とし、利用者の設定でだけ決まる。ワークスペースの設定では上書きできない。言語サーバーは文法と文法が取り込むライブラリを読むだけで文法の Haskell を動かさないので、`capabilities.untrustedWorkspaces` を `limited` と宣言し、信頼していないワークスペースでも、利用者の設定の `peg-hs.path` で言語サーバーを起動する。`restrictedConfigurations` に `peg-hs.path` を挙げる（[ADR 0080](adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)）

Neovim と Helix は、tree-sitter の文法と言語サーバーを設定して使う。
Neovim では、nvim-treesitter で、tree-sitter の文法を clone せずに GitHub のリリースのタグから入れられる（[ADR 0074](adr/0074-neovim-tree-sitter-from-github.md)）。
README の設定は、保存時に言語サーバーで整形する設定を含む（[ADR 0069](adr/0069-richer-highlighting-and-format-on-save.md)）。
エディタごとの手での確認の記録は `docs/editors/` に置く（[ADR 0044](adr/0044-release-v0-1-0.md)）。

## 文法定義の記法

記法は Ford の PEG 表記を基礎に、型注釈とセマンティックアクションを加える。
確定した記法は [ADR 0004](adr/0004-peg-notation.md) に定め、利用者向けの解説は [docs/syntax.md](syntax.md) に置く。
解説の英語版は [docs/syntax.en.md](syntax.en.md) に置く。

```
%module Example.Parser

%{
import Data.Text (unpack)
}%

# 加算式
Expr :: Int
Expr <- l:Expr '+' r:Term { l + r }
      / Term

Term :: Int
Term <- ds:$[0-9]+ { read (unpack ds) }
```

規則は型注釈（`::`）と定義（`<-`）の組で書き、選択肢ごとに**アクション**（その選択肢が成功したときの値を作る式）をブレース内の Haskell 式として与える。
部分式の結果は `名前:` の束縛で参照し、消費した入力そのものは `$` キャプチャで `Text` として取る。
アクションでは暗黙の予約束縛 `_span` で選択肢の消費範囲を参照できる（[ADR 0008](adr/0008-source-positions.md)）。
アクションを省略した選択肢は、値を持つ要素がちょうど一つのときその値をそのまま返す。
型注釈が `()` の規則では、`()` 以外の値を持つ要素が一つもない選択肢もアクションを省略でき、値は常に `()` になる（[ADR 0063](adr/0063-omit-unit-actions.md)、[ADR 0064](adr/0064-unit-rules-always-return-unit.md)）。
要素のない選択肢（`S <- 'a' /` の後ろの空の選択肢）は、型注釈が `()` の規則でもアクションを省略できず、`{ () }` のようにアクションを書く。
型注釈は省ける。値を持たない、型注釈のない規則の型は `()` で、型注釈 `()` の規則と同じに扱う。引数付き規則と雛形は、引数を宣言する場所が型注釈しかないので、型注釈を省けない（[ADR 0066](adr/0066-omit-unit-type-annotations.md)）。
`%syntax` の文法では、型注釈のない規則の、アクションを省略した選択肢は、値を持つ要素の数と型によらず値を `()` とする（[ADR 0068](adr/0068-untyped-rules-in-syntax-grammars.md)）。
`%syntax` のない文法で、型注釈もアクションもない規則は、値から型を推論するか、型と構築子を生成する。構築子の名前は選択肢の末尾の `@名前` で、生成する型の導出するクラスは `%deriving` で指定する（[ADR 0075](adr/0075-generated-types-for-rules-without-actions.md)）。
モジュール名は `%module` ディレクティブで宣言し、import と補助関数は `%{ ... }%` の **verbatim ブロック**（生成モジュールにそのまま写す Haskell のコード）に書く。
コメントは `#` から行末までとする。

## 配布と版

公開するパッケージは peg-runtime、peg-grammar、peg-codegen、peg-lsp、peg-cli、peg-hooks の六つである（[ADR 0009](adr/0009-hackage-publication.md)、[ADR 0044](adr/0044-release-v0-1-0.md)、[ADR 0085](adr/0085-generate-modules-in-the-build-with-setup-hooks.md)）。
peg-lsp は peg-cli が依存するので、peg-cli を Hackage から入れるために公開する。
そのため、言語サーバーの API も PVP の対象になる。
適合性テストのパッケージ peg-conformance は公開しない。
エディタの文法と VS Code の拡張機能は、リポジトリの `editors/` で配布する。
TextMate と tree-sitter の文法は、GitHub の Releases の文法のアーカイブ（`peg-hs-editors-<版>.tar.gz`）と、実行ファイルのアーカイブの `editors/` にも入れる。tree-sitter の文法は生成済みのパーサー（`src/`）と問い合わせを含む。アーカイブの中身は `scripts/pack-editors.sh` が作る（[ADR 0073](adr/0073-editor-grammars-in-releases.md)）。

版は PVP（Haskell Package Versioning Policy）に従う。
1.0 までは 0.x とし、互換の崩れる変更は x を上げて示す（[ADR 0009](adr/0009-hackage-publication.md)）。
1.0 は、自己記述化の完了と Golem での実利用を条件とする。
生成モジュールが使う `Peg.Runtime.Internal` の変更も、互換の崩れる変更として扱う（[ADR 0046](adr/0046-docs-cli-and-ci-before-v0-1-0.md)）。

六つのパッケージは同じ版で出す（[ADR 0044](adr/0044-release-v0-1-0.md)）。
版の対応を考える手間をなくすためであり、変更のないパッケージの版も上がる。
リリースのタグは、cabal の版の上の三つの桁に `v` を付けたもの（`0.1.0.0` なら `v0.1.0`）とする。
四つめの桁は、タグを伴わない出し直しに使う。
プレリリースのタグは `v0.1.0-rc1` のように `-` の後に印を付け、cabal の版は `-` の前と同じ（`0.1.0.0`）とする。
PVP の版は rc を表せないためである。

リリースは GitHub の Release として公開し、六つのパッケージのソースのアーカイブと Haddock のアーカイブ（実行ファイルだけの peg-cli も含む。[ADR 0048](adr/0048-release-commands-and-haddock-of-peg-cli.md)）、`peg-hs` の実行ファイル（Linux の x86-64 と macOS の arm64）、エディタの文法のアーカイブ、wasm（`peg-hs.wasm`）、libpeghs のアーカイブ（`libpeghs-<版>-x86_64-linux.tar.gz` と `libpeghs-<版>-aarch64-macos.tar.gz`。[文法のインタプリタの C のライブラリ](#文法のインタプリタの-c-のライブラリ)）、それらのチェックサムを添付する。
リリースノートは変更を「追加」「変更」「削除」「修正」などに分け、各変更にコミットと ADR へのリンクを添える。
各パッケージは、版ごとの変更を英語の `CHANGELOG.md` に記録する。

Hackage への公開は、Release の内容を確かめた後に人が行う。
Hackage の資格情報を CI に置かないためである。
プレリリースでは、Hackage に候補を含めて何も上げない（[ADR 0058](adr/0058-no-hackage-candidates-for-pre-releases.md)）。
正式な版では、公開する前にまず候補として上げて表示を確かめ、その後に公開する。
Hackage に一度公開した版は取り消せないためである。

### wasm

文法の解析、生成、整形を、WASI preview1 の reactor の wasm にして、リリースに `peg-hs.wasm` という名前で添付する（[ADR 0078](adr/0078-grammar-analysis-in-wasm.md)）。
名前に版は入れない。版はタグで区別する。
ブラウザの Web Worker や Deno で、テキストで渡した文法に `peg-hs gen` と `peg-hs fmt` と同じことをする。
入力のテキストは、GHC を使わない文法のインタプリタで解析する（[ADR 0090](adr/0090-grammar-interpreter-without-ghc.md)）。

- **エクスポート**：`memory`、`_initialize`、`hs_init`、`malloc`、`free`、`analyze`、`format`、`parse`。呼ぶ側は `_initialize`、`hs_init(0, 0)` の順に一度ずつ呼んでから、`analyze`、`format`、`parse` を呼ぶ。
- **受け渡し**：要求は JSON を UTF-8 で書いた領域の先頭と長さで渡す。応答は新しく確保した領域で、先頭の 4 バイトが長さ（リトルエンディアン）、その後に JSON（`format` が `"cbor"` の `parse` の要求では CBOR）が続く。呼んだ側が `free` で解放する。Haskell の例外は捕まえて `{"error": ...}`（`format` が `"cbor"` の `parse` の要求では CBOR の map）で返す。長さが負のとき、または先頭と長さの和が線形メモリの大きさを超えるときは、要求を写さずに `{"error": "the request is outside the memory"}` を返す。要求の JSON の、文字列の外の `[` と `{` の入れ子が 256 段を超えるときは、JSON でない要求と同じく `{"error": ...}` を返す（[ADR 0080](adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)）。
- **`analyze`**：誤りと警告、書いたとおりの文法の構文木、生成した型の宣言、生成したモジュールを返す。モジュールは同じ要求の `peg-hs gen` が書くファイルとバイト単位で一致する。文法が取り込むライブラリは、要求の `"imports"` にパスからテキストへの対応として渡す。省略は空の対応で、対応にないパスは `cannot import P: no such file` の誤りになる。wasm はファイルを読まない。ライブラリの中の誤りと警告は、`"file"` に `%import` のパスを持つ（[ADR 0092](adr/0092-import-rules-from-other-grammars.md)）。省略できる `"sourceName"` は診断で根の文法を名指しし、既定は `Grammar.hpeg` である。構文木のノードは、種類、位置、短い文字列、子の並びを持つ同じ形のオブジェクトである。
- **`format`**：`peg-hs fmt` と同じ整形の結果を返す。
- **`parse`**：文法と入力のテキストと、省略できる `%entry` の規則の名前を受け取り、インタプリタで解析する。応答は、文法とインタプリタの誤り（`analyze` の誤りと同じ形）、受理したか、拒否したときの誤り（行、コードポイントで数えた桁、UTF-8 のバイトの位置、期待したもの、送出されたラベル、`renderParseError` の文言）、受理したときの CST である。CST のノードとトークンは、種類の名前、バイトの位置の範囲、束縛の名前、トークンの文字列、子の並びを持つ同じ形のオブジェクトである。この形の応答は、構文エラーから回復しない（[ADR 0090](adr/0090-grammar-interpreter-without-ghc.md)）。診断の文言で根の文法を名指すときは、省略できる `"sourceName"` を `analyze` と同じく使う。ライブラリは `analyze` と同じく `"imports"` で渡す（[ADR 0092](adr/0092-import-rules-from-other-grammars.md)）。
- **`parse` の形**：要求には `"format"` に `"tree"`、`"cst"`、`"json"`、`"cbor"` のどれかを書ける。省くか `null` なら `"tree"` で、上の応答を変えずに返す。ほかの三つは、`"tree"` と同じ文法の誤りを持ち、同じ文法、入力、entry、ライブラリで `peg-hs parse --interpret --format cst`、`json`、`cbor` が書くものを返す。`"cst"` は、`diagnostics`、`output`（標準出力の木を文字のまま）、`message`（標準エラーの行）の JSON の object である。`"json"` は `{"diagnostics":D,"result":R}` で、`R` は `--format json` の JSON から最後の改行を除いたものである。`"cbor"` は `diagnostics` と `result` の CBOR の map で、`result` の値は `--format cbor` のバイト列である。文法に誤りがあれば、result、output、message は `null` である。`format` が四つのどれでもなければ、JSON の `{"error": "format is not one of tree, cst, json or cbor"}` を返す。`format` は最初に読み、`"cbor"` と読めた後の要求の誤りと例外は CBOR の map の `{"error": ...}` で返す。応答の最初のバイトで、JSON（`{`、0x7B）と CBOR（0xA1 か 0xA2）を見分けられる（[ADR 0112](adr/0112-output-formats-of-the-wasm-parse.md)）。
- **`parse` の述語**：要求は `"predicates"` を持てる。値は、省略、`null`、`"ignore"` のどれかで、ほかは誤り `predicates is not "ignore" or null` である。`"ignore"` は、`peg-hs parse --interpret --ignore-predicates` と同じく、解釈できない述語を無視して文法を読み、四つの形式の全てで使える（[ADR 0113](adr/0113-c-library-of-the-grammar-interpreter.md)）。警告だけのときは、`diagnostics` に警告を入れ、ほかの要素は警告が無いときと同じ値を持つ。誤りがあるときは、インタプリタを作る段まで進んだときだけ、無視した述語の警告を誤りの前に置き、ほかの要素は今までと同じく `null` にする。プレイグラウンドは、形式 `"json"` か `"cbor"` に `"predicates": "ignore"` を付けて渡す。
- **import**：`wasi_snapshot_preview1` の `args_get`、`args_sizes_get`、`environ_get`、`environ_sizes_get`、`clock_time_get`、`clock_res_get`、`random_get`、`fd_write`（標準出力と標準エラーだけ）、`proc_exit` だけを import してよい。GHC のランタイムと C ライブラリが import する、この一覧の外の 13 個の関数（ファイルとポーリング）は、ビルドの後に wasm の中の関数で置きかえる。置きかえた関数は引数を読まずに誤りの番号を返す。`fd_prestat_get` は `EBADF`（8）、ほかは `ENOSYS`（52）である（[ADR 0079](adr/0079-stub-wasi-imports-outside-the-contract.md)）。

wasm は非公開のパッケージ `peg-wasm`（`wasm/`）から、コミットを固定した ghc-wasm-meta のツールチェーンで `scripts/build-wasm.sh` がビルドする。
要求と応答の形は、README の WebAssembly の節に書く。

## 意図的に採用しなかったもの

以下は検討の上で落とした。
それぞれの根拠は対応する ADR に記録する。

- **Warth らの seed-growing（OMeta 系）**：間接左再帰で結合性が壊れる既知の反例があり、正当性の根拠が弱い。形式意味論を持つ bounded left recursion を採る（[ADR 0001](adr/0001-bounded-left-recursion.md)）。
- **静的な左再帰除去**：文法変換で左再帰を消す方式は、構文木の形が変わるため再結合アクションの合成が必要になり、型付きアクションと両立しない（[ADR 0001](adr/0001-bounded-left-recursion.md)）。
- **Template Haskell quasiquoter**：生成器はスタンドアロンのコマンドとして提供する。生成のコアを純関数として設計しているので、TH のフロントエンドは後から追加できる（[ADR 0002](adr/0002-standalone-code-generator.md)）。
- **構文木だけを返すパーサー**：生成パーサーは型付きの AST を直接返す（[ADR 0003](adr/0003-typed-semantic-actions.md)）。ロスレスな構文木は、`%syntax` を書いた文法でだけ、もう一つの入口として加わる（[ADR 0019](adr/0019-lossless-syntax-tree.md)）。
- **構文木の書き換え**：構文木は読むためのものとし、書き換えの API は作らない。formatter は構文木を読んで新しい文字列を作る（[ADR 0019](adr/0019-lossless-syntax-tree.md)）。
- **可変な利用者状態**：Parsec 型の状態は、同じ規則と位置の評価が同じ結果を返すというメモ化の前提を壊す。解析中に変わらない解析環境と引数付き規則で代える（[ADR 0012](adr/0012-context-sensitive-extensions.md)）。
- **アクション内の副作用**：セマンティックアクションは純粋な Haskell 式に限る。左再帰の成長はアクションを複数回実行しうるため、副作用があると意味論が壊れる。
- **インクリメンタルパースとストリーミングパース**：入力は全体をメモリに載せた `Text` とする。
- **自動のエラー回復**：同期の位置を生成器が自動で探す回復、生成器による暗黙のラベルの挿入、回復の規則の自動の生成はしない。回復の位置は文法の作者がラベルと回復の規則で決める（[ADR 0021](adr/0021-error-recovery.md)、[ADR 0054](adr/0054-automatic-label-insertion.md)）。
- **結合性と優先順位のアノテーション**：yacc 系の `%left` `%prec` は導入しない。左再帰が書けるため、結合性は文法の形で表現できる。
- **整形と lint の設定**：整形の流儀を変える設定、lint の規則を加えたり止めたりする設定は持たない（[ADR 0032](adr/0032-grammar-formatter.md)、[ADR 0033](adr/0033-grammar-linter.md)）。
- **生成モジュールへの peg-hs の版の記録**：書くと、版を上げるたびにすべての生成物が変わる。互換が崩れるときにだけ変わる peg-runtime の版の範囲を書く（[ADR 0046](adr/0046-docs-cli-and-ci-before-v0-1-0.md)）。
- **生成器によるパスの書き換え**：GHC がどのディレクトリで動くかを生成器は知らないので、生成モジュールに記録するパスを生成器は相対パスに直さない（[ADR 0046](adr/0046-docs-cli-and-ci-before-v0-1-0.md)）。
- **ロケールに従う文字コード**：ファイルは UTF-8 だけを扱う（[ADR 0045](adr/0045-fixes-before-v0-1-0.md)）。
- **Hackage への自動の公開**、**Windows と x86-64 の macOS の実行ファイル**（[ADR 0044](adr/0044-release-v0-1-0.md)）。

## 設計原則

**決定性**。
生成器は同一の入力からバイト単位で同一の出力を生成する。
生成コードにタイムスタンプや実行した機械の情報を含めない。
例外は利用者が渡したパスであり、相対パスで渡せば機械によらず同じになる。
利用者が生成物をコミットしたとき、差分は文法の変更とだけ対応する。

**広い型、狭い実装**。
将来の拡張が予見される箇所（失敗のラベル、メモ化の制御）は型を先に広く取り、実装は当面の用途に絞る。
未実装の機能に遭遇したらエラーで停止し、黙って無視しない。

**生成コアの純粋性**。
文法から Haskell ソースへの変換は純関数として実装し、CLI はその薄いラッパーとする。
この分離が TH フロントエンドの後付けとテストの容易さの両方を支える。
言語サーバーも、メッセージの処理を純粋な関数とし、入出力と分ける（[ADR 0035](adr/0035-language-server.md)）。

**自己記述**。
`.hpeg` 記法のパーサーは、記法を peg-hs 自身で書いた文法から生成したものである（[ADR 0027](adr/0027-switch-to-self-hosted-parser.md)）。
記法の誤りの文言は、その文法のラベル（[ADR 0021](adr/0021-error-recovery.md)）から作る。

**依存の最小化**。
依存するライブラリは必要なものに限る。
引数の解析や表示の整形のように再実装が容易なものは、外部のライブラリに頼らず再実装する（[ADR 0036](adr/0036-parse-command.md)、[ADR 0037](adr/0037-cli-subcommands.md)）。

## モジュール構成

```
packages/
  peg-runtime   -- 生成コードが依存する実行時ライブラリ
                --   入力、位置、失敗（ラベル付き）、メモ化、左再帰、回復、ロスレスな構文木
  peg-grammar   -- .hpeg 記法のパーサー（自己記述）、文法 AST、静的検査、整形と lint、文法のインタプリタ
  peg-codegen   -- 文法 AST から Haskell ソースへの純関数変換
  peg-lsp       -- 言語サーバー
  peg-cli       -- コマンド peg-hs（gen、fmt、lint、label、lsp、parse、test、help）
  peg-hooks     -- 利用者のパッケージのビルドの中で生成する SetupHooks
  peg-clib      -- libpeghs。文法のインタプリタの C のライブラリ（非公開）
```

```
examples/
  hooks    -- peg-hooks を使う利用者のパッケージの例。CI でビルドして動かす
  peghs-c  -- libpeghs を使う C のプログラムの例。CI でビルドして動かす
```

```
editors/
  textmate         -- TextMate の文法
  tree-sitter-hpeg  -- tree-sitter の文法
  vscode           -- VS Code の拡張機能
  README.md        -- リリースのアーカイブに入れる、文法の説明
```

依存は `peg-cli → peg-codegen → peg-grammar → peg-runtime`、`peg-cli → peg-lsp → peg-grammar`、`peg-hooks → peg-codegen` の一方向とし、peg-runtime は他のどのパッケージにも依存しない。
peg-grammar が peg-runtime に依存するのは、自己記述の記法のパーサー（peg-hs 自身で生成したもの）を含むためである（[ADR 0015](adr/0015-implementation-deviations.md)）。
生成されたコードが依存するのは peg-runtime だけである。構文木の実行時の部分も peg-runtime に置く（[ADR 0019](adr/0019-lossless-syntax-tree.md)）。

```
conformance/
  peg-conformance  -- 実在する言語の文法による適合性テスト（非公開）
```

peg-conformance は公開パッケージ群とは分けて置き、Hackage には公開しない。
peg-clib も Hackage には公開せず、作った libpeghs のライブラリとして配る（[ADR 0113](adr/0113-c-library-of-the-grammar-interpreter.md)）。

```
wasm/
  peg-wasm  -- 文法の解析と生成の要求を JSON で受け取り、結果を JSON（parse の `cbor` の形では CBOR）で返す関数と、それをエクスポートする wasm の reactor（非公開）
```

peg-wasm も Hackage には公開しない（[ADR 0078](adr/0078-grammar-analysis-in-wasm.md)）。

## 適合性テスト

機構単位のテストに加えて、実在する言語の文法を peg-hs で書き、公開のテストスイートで検証する。
四つの言語は役割が異なる。

- **JSON**：生成器が実用文法を端から端まで処理できることの確認。全件の合格を要求し、その合格を非左再帰の生成器の完成の判定基準とする（[ADR 0010](adr/0010-json-conformance.md)）
- **CommonMark**：PEG の表現力の限界の測定。適合率と失敗の原因分類を記録して、記法の拡張を検討する根拠資料とする（[ADR 0011](adr/0011-commonmark-expressiveness-probe.md)）。拡張（[ADR 0012](adr/0012-context-sensitive-extensions.md)）と論理桁の受け渡し（[ADR 0018](adr/0018-tab-partial-consumption.md)）によって全件の適合を目指す
- **Lua 5.5**：左再帰の実用の規模での検証。`prefixexp`、`var`、`functioncall` の間接の左再帰と 12 段の演算子の優先順位を、マニュアルの構文のまま書く。公式のテストスイートの全ファイルの受理に加え、参照実装から作った正解で構造（優先順位と結合性）と拒否を検査する（[ADR 0022](adr/0022-lua-conformance.md)、[ADR 0025](adr/0025-lua-toml-implementation-deviations.md)）
- **TOML 1.1.0**：構文の後の検査との分担と、エラーからの回復の検証。キーの重複や表の再定義は文法の後の組み立てで拒否し、拒否した段階を記録する。toml-test の全件で回復の全域性とロスレス性を検査する（[ADR 0023](adr/0023-toml-conformance.md)、[ADR 0025](adr/0025-lua-toml-implementation-deviations.md)）

CommonMark の適合率と失敗分類、Lua の文法の書き換えの記録と計測、TOML の拒否の段階の集計のスナップショットは `docs/conformance/` に置く。

四つの言語のテストのデータは、コミットしない（[ADR 0123](adr/0123-fetch-conformance-data-instead-of-committing.md)）。
`conformance/json/`、`conformance/toml/`、`conformance/lua/`、`conformance/commonmark/` はそれぞれ `SOURCE` を持ち、`scripts/fetch-conformance.sh`（「文法のインタプリタで検証する 6 つの言語」の節で述べる）がデータを `conformance/data/<言語>/` に取得する。取得するものは、nst/JSONTestSuite の `test_parsing/`、toml-lang/toml-test v2.2.0 の `tests/`、www.lua.org の Lua 5.5.1 のテストスイート、commonmark/commonmark-spec 0.31.2 の `spec.txt` である。
テストは、TOML では `tests/files-toml-1.1.0` に載っているファイルを、Lua では一番上の `.lua` のファイルだけを読む。
[ADR 0121](adr/0121-fuzzing-of-grammar-loading-and-the-interpreter.md) の fuzzing は、JSON、Lua、TOML の入力を種に使い、そのディレクトリのどれかが無ければ失敗する。
WHATWG の文字参照の表（`conformance/data/whatwg-entities/`）だけは、コミットしたまま残す。これはテストの入力ではなく、`scripts/gen-entities.py` の入力である。

### 文法のインタプリタで検証する 6 つの言語

さらに 6 つの言語の文法を、生成したパーサーではなく文法のインタプリタで、各言語の公式のコンパイラが自分のテストに使うソースを入力にして検証する（[ADR 0114](adr/0114-conformance-of-six-languages-with-the-interpreter.md)）。
各文法は、最新の安定版の構文の全体を受けいれることを目指す。
ただし、言語ごとの ADR が除く構文は書かない。

| 言語 | テスト | 文法 | ADR |
| --- | --- | --- | --- |
| Rust | rust-lang/rust 1.100.1 | `conformance/rust/Rust.hpeg` | [ADR 0115](adr/0115-rust-conformance.md) |
| Scala 3 | scala/scala3 3.10.1 | `conformance/scala3/Scala3.hpeg` | [ADR 0116](adr/0116-scala-3-conformance.md) |
| F# | dotnet/fsharp v15.2.405 | `conformance/fsharp/FSharp.hpeg` | [ADR 0117](adr/0117-fsharp-conformance.md) |
| Koka | koka-lang/koka v3.2.9 | `conformance/koka/Koka.hpeg` | [ADR 0118](adr/0118-koka-conformance.md) |
| Idris 2 | idris-lang/Idris2 v0.8.0 | `conformance/idris2/Idris2.hpeg` | [ADR 0119](adr/0119-idris-2-conformance.md) |
| OCaml 5 | ocaml/ocaml 5.5.2 | `conformance/ocaml/OCaml.hpeg` | [ADR 0120](adr/0120-ocaml-5-conformance.md) |

結果は、文法を `peg-hs.wasm` か libpeghs で動かすデモページに載せる。
そのため、これらの文法と Lua の文法は、インタプリタが評価できる述語だけを使う。
`peg-hs parse --interpret` はどの文法も読み、`--ignore-predicates` を付けても警告を出さない。
述語は、`True`、`False`、二つの項の比較のどれかである。
項は、原子か、二つの原子の和か差であり、原子は、負でない 10 進の整数、`_col`、`Int` の型の引数の名前のどれかである。
生の文字列の `#` の数のように数を合わせる構文は、`Int` の引数で数える。
字下げで構造が決まる構文は、`_col` と、外側の字下げを持つ `Int` の引数を比べる。
アクションは構文木と AST を作るだけで、入力を受けいれるかどうかを決めない。

`conformance/<言語>/` には、文法と次のファイルを置く。

- `SOURCE`：テストを取得する場所。`キー=値` の行で、`repository`、`commit`、`sha256`（そのコミットの GitHub のアーカイブの SHA-256）、`license` を書き、`tag`（読み手のためのもの）、`license-files`、`include` は書かなくてもよい。JSON、TOML、Lua、CommonMark の `SOURCE` も同じキーを持つ。ただし、これらの言語には `manifest.tsv`、`golden/`、`cases/` は無い。GitHub にないアーカイブは、`repository` と `commit` の代わりに `url` を持ち、そのアーカイブの `sha256` を添える。`url` と、`repository`、`commit`、`tree` のどれかを両方書くと誤りである。ocaml/ocaml のアーカイブは `testsuite/tests` を含まないので、OCaml の `SOURCE` は、`sha256` の代わりに `tree-path` と `tree`（そのコミットでのその木の SHA-1）を持つ。
- `manifest.tsv`：入力の一覧。一行に一つの入力を、パスの順に書く。列は、リポジトリの根からのパス、`accept` か `reject`、入口の規則（開始規則は `-`）、記録を分ける群である。
- `golden/make-manifest.sh`：言語の参照実装で `manifest.tsv` を作る。参照実装が構文の誤りを報告しなければ `accept`、報告すれば `reject` とする。結果の決まらない入力（異常な終了、時間切れ、言語ごとの ADR が除くもの）は入れず、その数を理由ごとに書く。
- `cases/`：言語ごとの ADR の不変条件を確かめる小さな入力。名前は `adr<NNNN>_i<番号>_<内容>[.<入口>].<accept|reject>.<拡張子>` である。同じ名前で拡張子が `cst.json` のファイルは、期待する CST の形を持つ。CST の形は、`peg-hs parse --interpret --format json` の `cst` の、型が `rule` と `error` のノードを `{"type", "kind", "children"}` にしたもので、字句と範囲とラベルを除く。

テストのファイルはコミットしない。
`scripts/fetch-conformance.sh [--all] <言語>` は、`SOURCE` が指すアーカイブ（コミットのもの、または `url` のもの）をキャッシュのディレクトリ（`PEGHS_CONFORMANCE_CACHE`、既定は `$HOME/.cache/peg-hs-conformance`）に取得し、SHA-256 を `SOURCE` と比べる。
`tree-path` と `tree` があるときは、そのコミットだけを `git fetch --depth 1` でキャッシュの bare リポジトリに取り、木の SHA-1 を比べる。
一致しなければ、取得したものを消し、何も展開せずに終了コード 1 で終わる。
一致すれば、アーカイブの一番上のディレクトリを除いて、次のうち最初に当てはまるものを `conformance/data/<言語>/` に展開する。`--all` を付けると、手元で `golden/make-manifest.sh` を動かすために、全体を展開する。`manifest.tsv` があれば、そのファイルと `license-files` のファイルを展開する。`include` があれば、空白で区切ったそのパス（ディレクトリならその下の全て）と `license-files` のファイルを展開する。どれも無ければ、全体を展開する。
アーカイブに無いパスがあれば、終了コード 1 で終わり、`conformance/data/<言語>/` は前のままである。
`url` のアーカイブは、キャッシュに URL の最後の名前で置く（[ADR 0123](adr/0123-fetch-conformance-data-instead-of-committing.md)）。

参照実装は、ワークフロー `.github/workflows/golden-<言語>.yml` でだけ動かす。
このワークフローは、ブランチ `golden/<言語>` への push と手動の起動でだけ動き、プルリクエストの CI では参照実装を動かさない。
各ワークフローは、参照実装を入れ、`SOURCE` のテストを取得し、`golden/make-manifest.sh` を二回動かして二つの一覧を `cmp` で比べ、一覧を成果物として上げる。
`manifest.tsv` は、その成果物からコミットする。

`scripts/conformance-languages.sh <言語> <LIBPEGHS> <PEG_HS> [--snapshot | --cases]` は、libpeghs で言語を検証する。
言語に文法が無ければ、終了コード 0 で終わる。
まず `cases/` の入力を `packages/peg-clib/test/codes.c` で解析し、戻り値をファイル名の期待と、CST の形を `cst.json` と比べる。
`--cases` を付けたときは、ここで終わる。
続けて `manifest.tsv` の全ての入力を解析し、群ごとと全体で、`accept` の数と 0 を返した数、`reject` の数と 1 を返した数、期待と違った数、2 を返した数（UTF-8 でない入力）、ほかを返した数を書く。
期待と違った `accept` の入力は、最初の構文エラーの期待した記号ごとに数える。
CI のジョブ `conformance-languages` は、6 つの言語のそれぞれで、これを `--snapshot` を付けて動かす。
ジョブが失敗するのは、文法を読めないか警告があるとき、`cases/` の入力が違う戻り値か違う CST の形を返したとき、取得に失敗したとき、0、1、2 のほかを返した入力があるとき、2 を返さない最初の 20 の入力で `codes.c` の戻り値と `peg-hs parse --interpret --format json` の終了コードが違うときである。
期待と違う入力があっても、ジョブは失敗しない。
文法を足したときと数が変わったときに、その数を `docs/conformance/<言語>/` に記録する。

## ファジング

文法の読み込みとインタープリターは、生成した文法と入力で fuzzing する（[ADR 0121](adr/0121-fuzzing-of-grammar-loading-and-the-interpreter.md)）。
対象は、`peg-hs parse --interpret`、wasm の reactor、libpeghs が共有する段である。文法のテキストからインタープリターを作る `Peg.Lsp.Interpret` の `interpreted` と、インタープリターで入力を読む `interpretValueRecover` の二つを対象にする。
peg-codegen のテストスイート `fuzz` は、すべてのケースで次の三つの不変条件を確かめる。

- **I1**：UTF-8 で 4096 バイト以下の任意の文法のテキストと、`RejectPredicates` と `IgnorePredicates` のそれぞれについて、`interpreted` は例外なしで終わる。文法を拒否するときは、その誤りは空でない
- **I2**：I1 で読み込めた任意の文法と、UTF-8 で 4096 バイト以下の任意の入力について、`interpretValueRecover` は例外なしで終わる。結果は、libpeghs が書く JSON まで評価する
- **I3**：比べ合わせの文法（`Fixture.Differential`、[ADR 0090](adr/0090-grammar-interpreter-without-ghc.md)）の 50 の entry のそれぞれと、長さ 64 以下の任意の入力について、インタープリターと生成したパーサーは同じ結果を返す

各ケースは、5 秒と、そのスレッドのアロケーション 4,000,000,000 バイトの上限の中で動く。
どちらかの上限を超えたケースや、例外を出したケースは失敗になり、失敗はそのケースを示す。

文法のテキストは、三種の生成器で等しい割合で作る。

- **乱文字列**：文法の記法の文字から作る。半分のケースでは、先頭に `%module M` の行を置く
- **変異**：リポジトリの文法（`packages/*/test/fixtures/*.hpeg` と `conformance/**/*.hpeg`）に、1〜3 回の変異を加える。変異は、範囲の削除、範囲の複製、別の文法の範囲の差し込み、一文字の置き換えである
- **入れ子**：群の括弧と前置と後置の演算子からなる 0〜300 段の入れ子を一本持つ文法を作る。256 段の上限の両側を含む

I2 の入力は、文法の文字列のリテラルと文字クラスの文字から作り、1 割をサロゲートを除く任意の Unicode の文字にする。
適合性テストの JSON、Lua、TOML の文法から作った文法では、その言語のテストスイートのファイルの変異も入力にする。
I3 の入力は、`a`、`b`、`c` からなり、1 割をほかの任意の文字にした文字列である。
4096 バイトを超えたテキストは、文字の境目で切る。

PR と定期の実行は、ケースの数とシードが異なる。
`ci.yml` のジョブ `fuzz` は、`ci.yml` に書いた固定のシードから、プロパティごとに 2,000 ケースを動かす。そのため、生成器と種とライブラリが同じなら、PR は同じケースを動かす。
`.github/workflows/nightly-fuzz.yml` は、毎日 19:00 UTC に main の先端で、毎回新しいシードからプロパティごとに 100,000 ケースを動かす。
失敗したときは、失敗を再現するオプション（`--quickcheck-replay=...`）と縮めたケースをジョブの要約に書き、ログを artifact に残す。
定期の実行が失敗すると issue を作り、次に通った実行がそれを閉じる。

fuzzing が見つけたケースは `packages/peg-codegen/test/fuzz/regressions/` に置く。
一つのケースは、文法の `<name>.grammar` と、I2 のときの入力の `<name>.input` の組で、`<name>` は直した ADR の番号を入れた `adr<NNNN>_<内容>` である。
壊れた文法が `peg-hs fmt --check` と `peg-hs lint` を落とさないように、拡張子は `.hpeg` にしない。
テストスイートは、乱数のケースの前に、このディレクトリのすべてのケースを I1 と I2 で確かめる。
fuzzing が見つけた欠陥は、欠陥ごとの ADR で直し、その ADR がケースをこのディレクトリに足す。

## 開発順序

最初の段階の順は、peg-runtime → peg-grammar → peg-codegen（左再帰なし）→ JSON の適合性テスト → ベンチマーク → 左再帰対応 → CommonMark の表現力測定 → 文脈依存の拡張と再測定 → 自己記述化である。
この順と、段階と ADR の対応は [ADR 0013](adr/0013-roadmap-toolchain-memo.md) に定めている。
その後に、言語拡張の指定（[ADR 0016](adr/0016-language-extensions.md)）、メモ化の選択（[ADR 0017](adr/0017-nomemo-implementation.md)）、タブの部分消費（[ADR 0018](adr/0018-tab-partial-consumption.md)）、ロスレスな構文木（[ADR 0019](adr/0019-lossless-syntax-tree.md)）を実装した。
エラーからの回復（[ADR 0021](adr/0021-error-recovery.md)）の後に、Lua（[ADR 0022](adr/0022-lua-conformance.md)）と TOML（[ADR 0023](adr/0023-toml-conformance.md)）の適合性テストを行った。二つは互いに独立である。Lua の前に、入れ子の左再帰の評価の回数の修正（[ADR 0024](adr/0024-discard-seed-dependents-only.md)）を行った。
自己記述のパーサーへの切り替えは、手書きのパーサーと同じ結果を返すことを確かめ、CommonMark の全件適合を含むすべての検査に合格した後に行った（[ADR 0015](adr/0015-implementation-deviations.md)、[ADR 0027](adr/0027-switch-to-self-hosted-parser.md)）。
その後に、単位の値（[ADR 0030](adr/0030-unit-values-are-not-counted.md)）、規則の雛形（[ADR 0031](adr/0031-rule-templates.md)）、サブコマンドへの分割（[ADR 0037](adr/0037-cli-subcommands.md)）、整形（[ADR 0032](adr/0032-grammar-formatter.md)）、lint（[ADR 0033](adr/0033-grammar-linter.md)）、シンタックスハイライト（[ADR 0034](adr/0034-syntax-highlighting.md)）、言語サーバー（[ADR 0035](adr/0035-language-server.md)）、解析の表示（[ADR 0036](adr/0036-parse-command.md)）の順に実装した。
最初のリリース `v0.1.0-rc1` は、リリースの範囲と手順（[ADR 0044](adr/0044-release-v0-1-0.md)）、使い勝手と移植性の修正（[ADR 0045](adr/0045-fixes-before-v0-1-0.md)）、文書と CLI の細部の修正（[ADR 0046](adr/0046-docs-cli-and-ci-before-v0-1-0.md)）を実装した後に打った。
ADR の連番は決定の順であり、実装の順ではない。

左再帰を後置するのは、非左再帰のパックラットパーサーが先に実働していれば、成長ループの追加が「メモ表の初期値と更新規則の変更」として局所化できるためである。
最初から左再帰を組み込むと、バグが基礎機構のものか成長ループのものかを切り分けられない。

## 未決事項

以下は残課題として保持し、この文書では確定させない。

- 回復の規則に覆われた位置へのラベルの挿入。回復の規則を持たないラベルの送出を外側のラベルの回復で受け止めるよう、実行時の意味論を変える必要がある（[ADR 0054](adr/0054-automatic-label-insertion.md)）
- ラベルの安全性の検査が証明できない形。Golem の文法は、次の理由で 14 個のラベルに `%safe` を付けている。いずれも検査の近似が粗いための偽陽性である（[ADR 0029](adr/0029-label-safety-implementation-deviations.md)、[ADR 0038](adr/0038-label-check-precision-and-strip-labels-entries.md)）
  - 規則の引数の値を比べない。`Ind(ind)` と `Ind(ind + 2)` が読む字数の違いがわからない
  - 確定した先頭のリテラルを、後に続く選択肢との比較にだけ使い、繰り返しの後ろでは使わない
  - 二つのループを比べられない
  - 一致した規則の中を見ない。一致した行が特定の文字で始まることがわからない
  - 意味述語の値（`r == h` など）を知らない。意味述語が判定する文字の範囲の宣言も、[ADR 0038](adr/0038-label-check-precision-and-strip-labels-entries.md) が別に回したまま残っている
- VS Code の拡張機能の vsix の作成と Marketplace への公開（[ADR 0044](adr/0044-release-v0-1-0.md)）。いまはリポジトリの `editors/` から入れる
- Helix で、tree-sitter の文法を clone せずに git から入れる例（`[[grammar]]` の `source` の `git`、`rev`、`subpath`）。確かめていないので README に載せていない（[ADR 0074](adr/0074-neovim-tree-sitter-from-github.md)）

## 参考文献

- Ford, B. 2004. Parsing Expression Grammars: A Recognition-Based Syntactic Foundation. POPL 2004.
- Medeiros, S., Mascarenhas, F., Ierusalimschy, R. 2014. Left Recursion in Parsing Expression Grammars. Science of Computer Programming 96.
- Warth, A., Douglass, J., Millstein, T. 2008. Packrat Parsers Can Support Left Recursion. PEPM 2008.（比較対象。採用しない）
- Maidl, A. M., Mascarenhas, F., Medeiros, S., Ierusalimschy, R. 2016. Error Reporting in Parsing Expression Grammars. Science of Computer Programming 132.
