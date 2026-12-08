# ADR 0104: 増分の構文解析の引用符の規則を `HsChar` に合わせる

Status: accepted-pending

## 文脈

[ADR 0071](0071-incremental-parsing-in-the-language-server.md) は、言語サーバーの増分の構文解析が、文書を断片に分けて解析した結果を、文書全体を解析した結果と同じにすると決めた。
断片の末尾で括弧が開いたままなら、`open` が「開いている」と判定し、次の断片とつないで解析し直す。
[ADR 0094](0094-fixes-of-recovered-labels-duplicate-alternatives-and-incremental-quotes.md) は、`open` を記法の文法の字句（`HsChar` と `HsIdent`）に合わせた。
ただし、逆斜線で始まらない文字リテラルの扱い（同じ行で閉じた引用符の間は文字リテラル）は変えないと決めた。

この変えなかった規則が、全体の解析と食い違う。
記法の文法の `HsChar` は、逆斜線で始まらない文字リテラルを `'x'`（一文字）だけとして読み、ほかの `'` は単独の引用符として読む。
`open` は、同じ行で閉じた引用符の間を、長さによらず文字リテラルとみなし、その間の括弧を数えない。
そのため、全体の解析では括弧が開いたままの断片を、`open` は「閉じている」と判定し、断片をつながない。
その結果、断片ごとの解析の誤りが、全体の解析の誤りと違うものになる。

`open` の注釈（`packages/peg-grammar/src/Peg/Grammar/Incremental.hs:216-217`）は、この規則が「開いている側に誤る」と書いている。
実際には、引用符の間の括弧を読み飛ばすので、「閉じている」側に誤る。

## 調査した事項

- main（cca7361）で次を動かすと、peg-grammar のプロパティテスト「a random sequence of edits: every version is the same as its whole parse」が失敗した。
  ```
  cabal-3.16.1.0 test peg-grammar-test --test-show-details=direct --test-options='-p "/random sequence of edits/" --quickcheck-replay="(SMGen 3521667662001158203 11173719661270850209,79)"'
  ```
  出力の一部は次のとおりである。
  ```
  errors: [(Just "action",(106,137),Pos {posOffset = 106, posLine = 9, posColumn = 24}),(Just "decl",(153,160),Pos {posOffset = 153, posLine = 11, posColumn = 5})] instead of [(Just "action",(161,161),Pos {posOffset = 161, posLine = 12, posColumn = 1})]
  ```
  失敗した版の文書には、閉じていないアクションの本文 `ActionCode@99..161 " 'read (T.unpack W <- (/ '\\t')* { () }\nT<p> :: ()\nT<p>) <-p W\n"` が含まれる。
- `Incremental.hs:236` の `'\'' : rest | Just rest' <- quoted rest -> go d rest'` が、同じ行で閉じた引用符の間を読み飛ばす。`quoted`（`Incremental.hs:247-252`）は、改行の前にある次の `'` までを一つのリテラルとして返す。途中の逆斜線とその次の一文字は読み飛ばす。
- `open` の写し（`%{` の分岐を除く）を `runghc` で動かし、今の規則と、下の「実装すること」の規則で判定した。出力は次のとおりである（old が今の規則、new が新しい規則で、`True` が「開いている」）。
  ```
  "{ 'a' }"       old=False new=False
  "{ '(' }"       old=False new=False
  "'read (x '"    old=False new=True
  "'\\t' ("       old=True  new=True
  "x' ( y'"       old=True  new=True
  "{ 'read (T.unpack W <- (/ '\\t')* { () }" old=False new=True
  ```
  最後の行は、失敗した版のアクションの一行めである。今の規則は `'read (T.unpack W <- (/ '` を一つのリテラルとみなし、間の `(` 二つを数えない。
- `packages/peg-grammar/grammar/Peg.hpeg:355-357` の `HsChar` は次の三つの選択肢を持つ。
  ```
  HsChar <- '\'' '\\' . (!'\'' .)* ('\'' ^hschar)
         / '\'' . '\''
         / '\'' !'\\'
  ```
  二つめは一文字の文字リテラル `'x'`、三つめは単独の引用符である。全体の解析は、上のアクションの `'read` の `'` を三つめの選択肢で読み、`(` 二つを括弧として数える。
- 上の種の編集の列から縮めた次の列を、`packages/peg-grammar/test/Incremental.hs` の `editBases !! 0` に順に当て、版 0 から版 9 までを、直前の版の断片の表を引きついで解析するテストを書いた。
  ```
  [Insert 9 "'", Insert 55 " / ", Delete 80 1, Insert 188 ")", Delete 58 13, Delete 68 15, Insert 48 " ", Insert 100 "'", Delete 116 6]
  ```
  main（cca7361）では、このテストが次の出力で失敗した。
  ```
  version 9:
  errors: [(Just "action",(106,141),Pos {posOffset = 106, posLine = 9, posColumn = 24}),(Just "decl",(154,165),Pos {posOffset = 154, posLine = 11, posColumn = 2})] instead of [(Just "action",(166,166),Pos {posOffset = 166, posLine = 12, posColumn = 1})]
  ```
- `grep -rl Incremental verification/` の出力は空である。verification の固定ソースの検査は `Incremental.hs` に触れない。

## 実装すること

- `open` は、逆斜線で始まらない文字リテラルを、`HsChar` の二つめの選択肢と同じく `'x'`（引用符、任意の一文字、引用符）だけとして読み飛ばす。`HsChar` の `.` は改行にも当たるので、一文字が改行の場合も読み飛ばす。
- それ以外の `'` は、`HsChar` の三つめの選択肢と同じく単独の引用符として読み、その後の文字を続けて読む。引用符の後の括弧は括弧として数える。
- `quoted` は使われなくなるので消す。
- `open` の注釈を、上の規則と、`HsChar` のどの選択肢に合わせたかを書いたものに改める。「開いている側に誤る」の記述は消す。
- この ADR を採択したら、[ADR 0094](0094-fixes-of-recovered-labels-duplicate-alternatives-and-incremental-quotes.md) のステータスを、`part` を「増分の構文解析の `open` を記法の文法の字句に合わせる」とした変更が付く `superseded` にする。変えるのは、その節の「逆斜線で始まらない文字リテラルの扱いは変えない」の一項目である。[ADR 0094](0094-fixes-of-recovered-labels-duplicate-alternatives-and-incremental-quotes.md) の文脈にある同じ趣旨の記述は、決定ではないので変更の対象にしない。

## 実装しないこと

- `open` を記法の文法の字句の規則から自動で作ること。理由は [ADR 0094](0094-fixes-of-recovered-labels-duplicate-alternatives-and-incremental-quotes.md) と同じで、食い違いはプロパティテストで見つける。
- 今の規則と新しい規則の両方で判定し、どちらかで開いていれば「開いている」とすること。今の規則は `HsChar` に根拠がなく、残す理由がない。
- `open` を変えず、`action` などのラベルの誤りを持つ断片をつなぐこと。ラベルのない形（テンプレート引数の `HsParen` など）を拾えず、規則が場当たりになる。
- `open` で括弧の種類を区別すること（[ADR 0094](0094-fixes-of-recovered-labels-duplicate-alternatives-and-incremental-quotes.md) と同じ）。
- 断片の末尾が `'\` で終わる場合の扱いを変えること。今の規則でも新しい規則でも単独の引用符として読む。全体の解析との食い違いは、調べていない。

## 不変条件

- `I1`: どの文書とどの編集の列についても、各版の断片ごとの解析の構文の誤りと構文木は、その版を全体として解析した結果と同じである（[ADR 0071](0071-incremental-parsing-in-the-language-server.md) の性質を、この ADR の規則の下で保つ）。
- `I2`: `open` は、`'x'` の形（引用符、一文字、引用符）でなく、逆斜線が続かない `'` を一文字として読み、その `'` から断片の末尾までの括弧を数える。
- `I3`: `open` は、`'x'` の形の文字リテラルを読み飛ばし、`x` が括弧でも数えない。逆斜線で始まる文字リテラルと、識別子の中の `'` は、[ADR 0094](0094-fixes-of-recovered-labels-duplicate-alternatives-and-incremental-quotes.md) の規則のまま読む。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| `'read (x '`（同じ行で閉じた複数文字の引用符の間に開き括弧） | 開いている | I2 |
| `{ 'a' }`（一文字の文字リテラル） | 閉じている | I3 |
| `{ '(' }`（一文字の文字リテラルが開き括弧） | 閉じている | I3 |
| `'\t' (`（逆斜線で始まる文字リテラルの後の開き括弧） | 開いている | I3 |
| `x' ( y'`（識別子の中の引用符） | 開いている | I3 |
| 調査した事項の編集の列を `editBases !! 0` に当てた版 0 から版 9 | すべての版で、断片ごとの解析が全体の解析と同じ | I1 |

## 受けいれ条件

- `A1`: 既存のプロパティテスト「a random sequence of edits: every version is the same as its whole parse」が、調査した事項の種で通る。
- `A2`: [ADR 0094](0094-fixes-of-recovered-labels-duplicate-alternatives-and-incremental-quotes.md) のステータスが上の `part` の付く `superseded` になり、`adr-guard check-status` が通る。

## テスト設計

先に書き、今の実装で失敗させる。

- `ADR 0104 I1: …` の名前で、調査した事項のテストを `packages/peg-grammar/test/Incremental.hs` の増分の構文解析のテストに加える。`editBases !! 0` を基とし、編集の列を順に当てた版 0 から版 9 を、直前の版の断片の表を引きついで解析し、すべての版が全体の解析と同じことを確かめる。今の実装では版 9 で失敗する。
- `ADR 0104 I2: …` の名前で、`open` の単体のテストに、表の `'read (x '` を加える。今の実装では「閉じている」と判定するので失敗する。
- `ADR 0104 I3: …` の名前で、`open` の単体のテストに、表の残りの四つの入力を加える。今の実装でも通るが、規則を変えた後に退行していないことを確かめるために置く。
- `A1` は、実装のプルリクエストで調査した事項の種を `--quickcheck-replay` で与えて確かめる。種は生成器が変わると別の入力を生むので、テストとしては残さない（[ADR 0094](0094-fixes-of-recovered-labels-duplicate-alternatives-and-incremental-quotes.md) と同じ理由）。
- 実装のプルリクエストで、プロパティテストの試行回数を一時的に増やして通ることを確かめ、回数と結果を書く。コミットする試行回数は変えない。
- `A2` は、実装のプルリクエストで `adr-guard check-status` と `adr-guard trace` を動かして確かめる。

## トレードオフ

- 括弧を含む複数文字の PEG のリテラル（`'(('` など）がアクションの中にあると、`open` は「開いている」と判定しやすくなる。そのぶん断片をつなぐ回数が増え、言語サーバーの解析の時間が増えうる。結果は全体の解析と同じになる。時間の増え方は測っていない。実装のプルリクエストで、[ADR 0102](0102-judge-performance-budgets-in-ci.md) の予算の判定で確かめる。
- `open` の字句の模型は、引き続き `HsChar` と `HsIdent` の写しである。記法の文法の字句を変えたら、`open` も直す必要がある。

## 参考文献

- [ADR 0071](0071-incremental-parsing-in-the-language-server.md)：言語サーバーの増分の構文解析
- [ADR 0094](0094-fixes-of-recovered-labels-duplicate-alternatives-and-incremental-quotes.md)：増分の構文解析の引用符を直す
- [ADR 0102](0102-judge-performance-budgets-in-ci.md)：性能の予算を CI の計測で判定する
