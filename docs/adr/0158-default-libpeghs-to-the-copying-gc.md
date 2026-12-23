# ADR 0158: libpeghs の既定をコピー GC に戻し、非移動型 GC による停止を防ぐ

Status: accepted-pending

## 文脈

`libpeghs` は、GHC のランタイムシステム（RTS）を非移動型 GC（`--nonmoving-gc`）で起動する（[ADR 0146](0146-reduce-stw-gc-pauses.md)）。
非移動型 GC は、古い世代の印付け（mark）を専用のスレッドで行い、Haskell のコードを実行するスレッド（mutator）と並行に進める。
[ADR 0146](0146-reduce-stw-gc-pauses.md) は、対話的な呼び出しで古い世代の GC（Gen 1）が全スレッドを止める時間を短くするために、この GC を選んだ。

ところが、この設定の `libpeghs` は、解析の途中で永久に止まることがある。
原因は、`libpeghs` のビルドに使う GHC 9.10.3 の RTS の不具合である。
止まるとエラーも出ず、同じプロセスで `libpeghs` を呼ぶほかのスレッドも戻らない。
この状態から抜けるには、プロセスを終了するしかない。
ただし、起きる頻度は分からない。
既定の設定のまま手元で 394 回動かしても、一度も止まらなかった。
RTS の逆アセンブルと、条件を変えた再現から、既定の設定でも起きうると判断した。

この不具合は、`libpeghs` を組み込むプログラムの利用者に届く。
mimoid の 6 言語のコンパイラは `libpeghs` を静的にリンクして配り、Emet も `libpeghs` を読み込んで解析に使える。
mimoid の CI では、Koka の試験が開始の直後に全て止まり、時間切れになることが二度あった。
その記録にはスレッドのスタックが無く、原因が同じだと確かめたものは無いので、同じ不具合だというのは推測である。

この ADR は、`libpeghs` の既定の GC をコピー GC に戻すことを決める。
比べた案は、非移動型 GC を外す案（案 1）、修正の入った GHC でビルドする案（案 2）、GHC 9.10.3 の RTS に修正を当てる案（案 3）である。

## 調査した事項

計測の環境は macOS 27.0（arm64）である。
`libpeghs` は `758ba17` のソースから作り、GHC 9.10.3 と、ghcup の公式の配布の GHC 9.12.5 を比べた。
計測の間、ほかの作業のためにロードアベレージが 318 から 340 あった。
そのため、経過時間はばらつきが大きく、CPU 時間と最大 RSS を主な根拠にする。
計測の条件は[計測の記録](../benchmarks/2026-12-23-libpeghs-gc.md)に、プログラムと生の値は [`docs/benchmarks/2026-12-23-libpeghs-gc/`](../benchmarks/2026-12-23-libpeghs-gc/) に置いた。

### 停止の原因

停止は、mutator が stack の印を待つループで起きる。
GHC 9.10.3 の `updateRemembSetPushStack`（`rts/sm/NonMovingMark.c:793`）は、mark のスレッドが処理中の stack に出会うと、`while (needs_upd_rem_set_mark((StgClosure *) stack))` で印が付くまで待つ。
この判定は、大きな stack では、ブロックのフラグ `bd->flags` を通常の読み出しで調べる。

コンパイルされた RTS は、このフラグをループの中で読み直さない。
配布されている `libHSrts-1.0.2_thr-ghc9.10.3.dylib` を逆アセンブルすると、ループの条件に使う値の読み出しは直前の `0x43f2c` にだけあり、ループの中（`0x43f50` から `0x43f58`）には無い。
したがって、印が付く前にループに入った mutator は、後で印が付いても気付かずに回り続ける。
回り続ける mutator は実行の権利（capability）を手放さないので、ほかのスレッドも Haskell のコードを実行できない。

上流の GHC は、フラグの読み書きを atomic な操作に変えて、この問題を除いた（コミット `75e629bf39`、GHC 9.12.4 に入っている）。
GHC 9.12.5 の RTS では、ループの中の `0x458e4` でフラグを読み直す。
2026-12-23 の ghcup のメタデータでは 9.10 系列の最も新しい版は 9.10.3 であり、9.10 系列に修正の入った版は無い。

### 再現

停止は、`libpeghs` を複数のスレッドから呼ぶ C のプログラム（`hang.c`、起動は `hang.sh`）で再現した。
このプログラムは、3 本のスレッドで Koka の文法を同時に読み込み、Koka の標準ライブラリを並列に解析する。
停止しやすくするために、一部の条件では、mark のスレッドが大きなオブジェクトに印を付ける直前のロックに 2 ms の遅延を入れた（`delay.c`）。

| GHC | GC の設定 | 遅延 | 停止した回数 / 実行した回数 |
| --- | --- | --- | --- |
| 9.10.3 | 既定（`-A64m --nonmoving-gc`） | なし | 0 / 394 |
| 9.10.3 | 既定に `-A256k` を足す | なし | 2 / 60 |
| 9.10.3 | 既定 | 2 ms | 8 / 23 |
| 9.10.3 | `--copying-gc` | 2 ms | 0 / 77 |
| 9.12.5 | 既定 | 2 ms | 0 / 96 |
| 9.12.5 | 既定に `-A256k` を足す | なし | 0 / 70 |
| 9.12.5 | 既定に `-A256k` を足す | 2 ms | 0 / 39 |

遅延を入れない既定の設定では、394 回のうち一度も再現していない。
止まったのは、割り当て領域を小さくして GC の回数を増やした条件の 2 回と、2 ms の遅延を入れた条件の 8 回だけである。
この 10 回の `sample` の記録はすべて残してあり、どれも上のループを回り続けていた。
コピー GC には mark のスレッドが無いので、遅延も停止も起こりようがない。

Linux の RTS の命令列と、Linux での再現は未確認である。
ソースは同じなので、コンパイラがフラグの読み出しをループの外に出せば、同じ停止が起きる。

### 非移動型 GC の効果と負担

[ADR 0146](0146-reduce-stw-gc-pauses.md) が非移動型 GC を選んだ根拠は、大きな入力での Gen 1 の最大の停止時間だった。
その記録（[Stop-The-World GC 削減調査](../research/2026-12-16-stop-the-world-gc.md)）では、`json-large-parse` の停止が 3.687 秒から 0.192 秒に縮んだ。
ただし、計測の対象は `peg-hs-bench` であり、`libpeghs` ではなかった。

`libpeghs` では、一つの文書を編集しながら解析し直す使い方（言語サーバーに当たる）と、読み込みと解析をして終わる使い方（コンパイラに当たる）を測った。
次の表は、GHC 9.10.3 の `libpeghs` で GC だけを変えた 3 回の計測の中央値である。

| 使い方 | 入力 | 指標 | 非移動型 GC | コピー GC |
| --- | --- | --- | --- | --- |
| 言語サーバー | 2.6 KB を 200 回 | 1 回の CPU 時間 | 9.1 ms | 8.9 ms |
| 言語サーバー | 2.6 KB を 200 回 | 最大 RSS | 97 MiB | 96 MiB |
| 言語サーバー | 38 KB を 60 回 | 1 回の CPU 時間 | 677 ms | 621 ms |
| 言語サーバー | 38 KB を 60 回 | 最大 RSS | 701 MiB | 284 MiB |
| コンパイラ | 2.6 KB の 1 ファイル | CPU 時間 | 170 ms | 140 ms |
| コンパイラ | 2.6 KB の 1 ファイル | 最大 RSS | 97 MiB | 94 MiB |
| コンパイラ | 計 598 KB の標準ライブラリ | CPU 時間 | 6.7 秒 | 5.1 秒 |
| コンパイラ | 計 598 KB の標準ライブラリ | 最大 RSS | 352 MiB | 212 MiB |

38 KB の入力での非移動型 GC の最大 RSS は実行ごとに変わり、ほかの計測も含めて 421 MiB から 773 MiB だった。
コピー GC では、どの計測でも 282 MiB から 284 MiB だった（どちらも GHC 9.10.3 の値）。

全スレッドを止める GC の時間は、`+RTS -S` の記録から求めた。
非移動型 GC の Gen 1 の値は、全スレッドを止める準備の時間と、印付けの終わりの同期の時間に分かれるので、別の行に書く。

各欄は、中央値 / 最大である。

| 入力 | GC の段階 | 経過時間（非移動型） | 経過時間（コピー） | CPU 時間（非移動型） | CPU 時間（コピー） |
| --- | --- | --- | --- | --- | --- |
| 2.6 KB | Gen 1 | 12 / 31 ms | 6 / 6 ms | 2 / 4 ms | 5 / 5 ms |
| 2.6 KB | Gen 1 の同期 | 2 / 26 ms | なし | 記録なし | なし |
| 38 KB | Gen 0 | 40 / 421 ms | 34 / 400 ms | 14 / 52 ms | 9 / 46 ms |
| 38 KB | Gen 1 | 108 / 396 ms | 138 / 504 ms | 30 / 55 ms | 30 / 69 ms |
| 38 KB | Gen 1 の同期 | 27 / 120 ms | なし | 記録なし | なし |
| 151 KB | Gen 0 | 256 / 899 ms | 28 / 667 ms | 60 / 114 ms | 12 / 72 ms |
| 151 KB | Gen 1 | 292 / 783 ms | 310 / 1,420 ms | 70 / 113 ms | 66 / 241 ms |
| 151 KB | Gen 1 の同期 | 34 / 266 ms | なし | 記録なし | なし |

経過時間は、負荷の高い機械で CPU の割り当てを待った時間を含む。
非移動型 GC が最大の停止を短くしたのは、38 KB 以上の入力の Gen 1 だけだった。
151 KB の入力では、Gen 1 の最大の停止は経過時間でも CPU 時間でも約半分になったが、Gen 0 の停止の中央値は、経過時間で約 9 倍、CPU 時間で 5 倍に延びた。
さらに、1 回の解析の CPU 時間は 2.4 秒から 4.8 秒に、最大 RSS は 760 MiB から 2,642 MiB に増えた。
151 KB の入力は、38 KB のファイルの本体を 4 回つないだものであり、Koka の標準ライブラリで最大のファイル（51 KB）の約 3 倍に当たる。

1 回の解析の経過時間の中央値は、非移動型 GC のほうがやや短い傾向があった。
実行の順序を入れ替えた計測も合わせると、38 KB の入力では、非移動型 GC の 13 回の実行で中央値 2.2 秒（0.9 秒から 3.1 秒）、コピー GC の 13 回の実行で中央値 2.5 秒（1.2 秒から 3.4 秒）だった。
2.6 KB の入力では、11 回ずつの実行で、それぞれ 9.6 ms（7.9 ms から 26.3 ms）と 17.2 ms（7.8 ms から 34.1 ms）だった。
どちらの入力でも範囲の大部分が重なるので、この差が GC によるものか、負荷のばらつきによるものかは分からない。
151 KB の入力では逆に、非移動型 GC の 22.5 秒に対してコピー GC は 11.6 秒だった。
負荷の低い環境での応答時間は未確認である。

### GHC を上げる案

GHC 9.12.5 は、`758ba17` のソースを変えずに `libpeghs` を作れた。
`cabal.project` の `with-compiler` だけを `ghc-9.12.5` に変え、`scripts/build-peghs.sh` で静的と動的のライブラリを作った。
停止は、上の表のとおり再現しなかった。

しかし、GHC を上げても、非移動型 GC の CPU 時間と RSS の負担は残る。
GHC 9.12.5 の `libpeghs` で 38 KB の入力を 60 回解析すると（1 回の計測）、1 回の CPU 時間は、非移動型 GC で 663 ms、コピー GC で 548 ms だった。
最大 RSS は、それぞれ 429 MiB と 287 MiB だった。

GHC の版は、`libpeghs` の外にも影響する。
peg-hs は ghcup が recommended とする版を使うと決めており（[ADR 0013](0013-roadmap-toolchain-memo.md)、[ADR 0057](0057-recommended-ghc-only.md)）、2026-12-23 の recommended は 9.10.3 である。
mimoid と Emet は `libpeghs` をソースから作り、どちらの CI も GHC 9.10.3 を入れている。
そのため、この案では三つのリポジトリの CI と、Emet を自分で準備する利用者の GHC を同時に変えることになる。

### RTS に修正を当てる案

GHC 9.10.3 の RTS に修正を当てるには、GHC をソースからビルドする必要がある。
`scripts/build-peghs.sh` は、入れてある GHC の RTS をそのままリンクするか写すので、RTS だけを作り直す手段を持たない。
この案では、peg-hs、mimoid、Emet の CI と、`libpeghs` を自分で作る利用者のすべてに、修正した GHC を配ることになる。
この案のビルドは試していない。

### 使っている側の版

| リポジトリ | 固定している peg-hs | `libpeghs` の使い方 | この不具合の影響 |
| --- | --- | --- | --- |
| mimoid | `758ba17`（`scripts/fetch-libpeghs.sh`） | 6 言語のコンパイラに静的にリンクする | 受ける |
| Emet | `758ba17`（`scripts/setup-peg-hs.sh`） | 指定するか見つけたときに読み込む | `libpeghs` で解析するときに受ける |
| Golem | `14cf6ae`（`cabal.project`） | 使わない。peg-hs の Haskell のパッケージを使う | 受けない。Golem の実行ファイルは `-N -A64m` のコピー GC で動く |

リリース済みの `libpeghs` は影響を受けない。
`--nonmoving-gc` を加えたコミット `557ba1d` は、手元にあるどのタグにも含まれていない。

## 実装すること

案 1 を採り、`libpeghs` の既定から非移動型 GC を外す。
停止の原因になるコードが動かなくなり、ビルドに使う GHC も、使う側の準備も変わらないからである。
案 2 も停止を除くが、recommended でない GHC を三つのリポジトリに求め、CPU 時間と RSS の負担も残す。
案 3 は、修正した GHC を作って配り続ける手間に見合わない。

### libpeghs の既定

`packages/peg-clib/cbits/peghs.c` の `peghs_start` が渡す `rts_opts` を、`--install-signal-handlers=no -A64m` にする。
この値は、[ADR 0146](0146-reduce-stw-gc-pauses.md) より前の値と同じである（[ADR 0135](0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md)）。
C の API、返す JSON と CBOR、`GHCRTS` を後から読む順序は変えない。

### 非移動型 GC の選択と警告

`GHCRTS=--nonmoving-gc` で非移動型 GC を選ぶ手段は残す。
`peg-hs lsp` を含む `peg-hs` の実行ファイルも同じ RTS を使うので、同じ手段の説明に警告を加える。
仕様書（英語版と日本語版）と `packages/peg-clib/README.md` に、GHC 9.10.3 でビルドしたものでは `--nonmoving-gc` を選ぶと永久に止まることがある、と書く。
仕様書にある、`peg-hs lsp` での利用を勧める文は除く。

### 前の ADR のステータス

実装と同じ変更で、[ADR 0146](0146-reduce-stw-gc-pauses.md) の「`libpeghs`（`peg-clib`）での `--nonmoving-gc` 既定有効化」の節をこの ADR が変えたことを、ステータスの行に記録する。
`peg-cli` についての決定と、[ADR 0146](0146-reduce-stw-gc-pauses.md) の I1 と I2 は変えない。
[ADR 0146](0146-reduce-stw-gc-pauses.md) の I3 と A3 は、この ADR の I1 から I3 と A1 が置き換える。

### 使う側の更新の順

不具合を利用者から除くには、使う側の固定も上げる。
次の順に進め、2 と 3 は各リポジトリの ADR で決める。

1. peg-hs で、この ADR を実装して `main` にマージする。
2. mimoid で、`libpeghs` の固定を 1 のコミットに上げ、コンパイラを作り直す。CI に `GHCRTS=--copying-gc` の回避を入れていれば、このときに外す。
3. Emet で、`scripts/setup-peg-hs.sh` の固定を 1 のコミットに上げる。

mimoid を先にするのは、`libpeghs` を実行ファイルに組み込んで配っており、利用者が `libpeghs` を差し替えられないからである。
Emet の更新は mimoid の更新を待たなくてよい。
Golem は `libpeghs` を使わないので、固定を変えなくてよい。

固定を上げるまでは、環境変数 `GHCRTS=--copying-gc` で停止を避けられる。

## 実装しないこと

- GHC の版の変更。ghcup の recommended が 9.12.4 以降になったときに、[ADR 0013](0013-roadmap-toolchain-memo.md) の方針に従って上げる。
- 修正した GHC または RTS の配布。
- GHC を上げた後に、非移動型 GC を既定に戻すこと。戻すには、`libpeghs` で停止時間が縮む計測を根拠にした新しい ADR が要る。
- `GHCRTS` で `--nonmoving-gc` を選んだときの拒否や自動の置き換え。
- `-A64m` の変更。

## 不変条件

- I1: `GHCRTS` を設定せず、ホストが先に RTS を起動していないとき、`libpeghs` が起動した RTS は非移動型 GC を使わず（`RtsFlags.GcFlags.useNonmoving` が偽）、割り当て領域は 64 MiB である。
- I2: `GHCRTS` を設定したとき、その値は `libpeghs` の既定より優先される。
- I3: ホストが先に `hs_init` を呼んでいるとき、`libpeghs` は RTS の設定を変えずに動く。
- I4: 同じ文法、入力、形式に対して `peghs_grammar_load` と `peghs_parse` が返すコードとバイト列は、この変更の前と同じである。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| `GHCRTS` なしで、初めて `libpeghs` を呼ぶ | 非移動型 GC は無効、割り当て領域は 64 MiB | I1 |
| `GHCRTS=-A16m` | 非移動型 GC は無効、割り当て領域は 16 MiB | I2 |
| `GHCRTS=--nonmoving-gc` | 非移動型 GC は有効、割り当て領域は 64 MiB | I2 |
| ホストが `hs_init` を済ませてから呼ぶ | ホストの RTS の設定のまま、結果を返す | I3 |
| 空の入力と、既存の `expected/*.tsv` のすべての入力 | 既存の期待値と一致する | I4 |

## 受けいれ条件

- A1: `scripts/test-peghs.sh` が、静的と動的の `libpeghs` のどちらでも成功する。
- A2: 仕様書の二つの版と `packages/peg-clib/README.md` が、コピー GC を既定とし、GHC 9.10.3 での `--nonmoving-gc` の停止を警告している。
- A3: `docs/benchmarks/2026-12-23-libpeghs-gc/` の `hang.sh` を、GHC 9.10.3 で作った `libpeghs` と既定の 2 ms の遅延で、同じ機械で続けて次の二通りに動かし、両方の条件を満たす。停止として数えるのは、`sample` の記録で `updateRemembSetPushStack` にいるスレッドがあるものだけとする。
  - `GHCRTS` なしで 60 回以上動かし、停止が 0 回である。
  - `GHCRTS=--nonmoving-gc` で動かし、停止が 1 回以上ある。

## テスト設計

`packages/peg-clib/test/rts.c` は、いま `useNonmoving` が真であることを確かめている。
これを、期待する割り当て領域と、期待する `useNonmoving` の値の二つの引数を取る形に変える。
`scripts/test-peghs.sh` は、次の三つの条件で呼ぶ。

- `ADR 0158 I1, A1: libpeghs starts the copying GC by default`: `GHCRTS` なしで、64 MiB と無効を確かめる。
- `ADR 0158 I2: GHCRTS overrides the allocation area`: `GHCRTS=-A16m` で、16 MiB と無効を確かめる。
- `ADR 0158 I2: GHCRTS selects the nonmoving GC`: `GHCRTS=--nonmoving-gc` で、64 MiB と有効を確かめる。解析は 1 バイトの入力だけなので、停止の条件になる大きな stack は現れない。

I3 は、`ADR 0158 I3: libpeghs keeps the runtime that the host has started` として、`rts.c` に、先に `hs_init` を呼んでから解析する場合を足して確かめる。
I4 は、`scripts/test-peghs.sh` にある `expected/*.tsv` との比較で確かめる。
A2 は、実装のレビューで確かめる。
A3 は、macOS の動的ライブラリの関数の差し替えを使うので CI に入れず、実装のときに手元で一度動かす。
`GHCRTS=--nonmoving-gc` の実行は、その機械と遅延で停止を捉えられることを確かめる対照である。
`hang.sh` が時間切れとして数えた実行のうち、`updateRemembSetPushStack` にいるスレッドが無いものは、停止に数えず、件数と `sample` の記録を別に残して原因を調べる。
結果は、`docs/benchmarks/` に、動かした日の日付を付けた新しいファイルで記録する。この ADR の計測の記録には書き足さない。

## トレードオフ

コピー GC では、大きな文書を解析するときの Gen 1 の停止が、非移動型 GC より長くなることがある。
負荷の高い機械での経過時間では、最大の停止が、38 KB の入力で 396 ms から 504 ms に、151 KB の入力で 783 ms から 1,420 ms に延びた。
同じ計測の CPU 時間では、最大の停止は、それぞれ 55 ms から 69 ms、113 ms から 241 ms である。
38 KB 以下の入力では、解析の経過時間も延びる可能性が残る。
一方、解析全体の CPU 時間と RSS は、測ったどの入力でもほぼ同じか小さくなる。
それでも、停止が延びることより、永久に止まることの害のほうが大きい。

`GHCRTS=--nonmoving-gc` を残すので、警告を読まない利用者は同じ停止に当たりうる。
修正の入った GHC で自分でビルドした利用者には役に立つ設定なので、拒否せずに文書で知らせる。

GHC を上げないので、不具合のある RTS は `libpeghs` に残る。
ただし、問題のコードは非移動型 GC でだけ動くので、既定の設定では実行されない。

## 参考文献

- [P1] [libpeghs の GC の比較と停止の再現](../benchmarks/2026-12-23-libpeghs-gc.md)（2026-12-23）
- [P2] [Stop-The-World GC 削減調査](../research/2026-12-16-stop-the-world-gc.md)
- [P3] GHC Team, [`rts/sm/NonMovingMark.c`（ghc-9.10.3-release）](https://github.com/ghc/ghc/blob/ghc-9.10.3-release/rts/sm/NonMovingMark.c)
- [P4] GHC Team, [rts/nonmoving: Use atomic operations to update bd->flags](https://github.com/ghc/ghc/commit/75e629bf3965ff523df53fba3576a0bd9950d156)
- [P5] ghcup, [ghcup-metadata `ghcup-0.0.9.yaml`](https://github.com/haskell/ghcup-metadata/blob/master/ghcup-0.0.9.yaml)（2026-12-23 に取得）
