# libpeghs の GC の比較と停止の再現（2026-12-23）

この記録は、[ADR 0158](../adr/0158-default-libpeghs-to-the-copying-gc.md) の根拠になる計測の条件と、[生の値](./2026-12-23-libpeghs-gc/)の読み方を示す。
結果の解釈は ADR に書く。

## 環境

- 機械: Apple M1 Max（10 コア、メモリー 64 GiB）、macOS 27.0（26A428）。
- 負荷: ほかの作業が動いており、ロードアベレージは 318 から 340 だった。経過時間はこの負荷の影響を受けている。
- `libpeghs`: peg-hs `758ba17`。GHC 9.10.3 で作った既存のビルドと、`cabal.project` の `with-compiler` を `ghc-9.12.5` に変えて作ったビルドを使った。どちらも動的ライブラリを使った。
- GHC 9.12.5: ghcup の公式の配布。

## 入力

- `req.json`: `peghs_grammar_load` に渡す要求である。mimoid `4a9596f` の `languages/koka/grammar/Koka.hpeg` の全文を `grammar` に、`null` を `entry` に、空のオブジェクトを `imports` に入れる。`hang.sh` が作業ディレクトリに作る。
- 2.6 KB と 38 KB の入力: 同じコミットの手順で用意した Koka の標準ライブラリの `std/core/unsafe.kk`（2,652 バイト）と `std/core/hnd.kk`（37,826 バイト）である。
- `big.kk`（151,112 バイト）: `hnd.kk` の全文の後に、`module` と `import` の行を除いた `hnd.kk` を 3 回つなぐ。

```sh
(cat hnd.kk; for i in 1 2 3; do grep -v '^module\|^import\|^pub import\|^public import' hnd.kk; done) > big.kk
```

## 計測のプログラム

- `bench.c`: 文法を一度読み込み、`PEGHS_CBOR_CST` で解析する。`lsp FILE N GAPMS` は、5 回の空回しの後、末尾の注釈を変えながら N 回解析する。`batch FILES...` は、渡したファイルを一度ずつ解析する。`req.json` のあるディレクトリで動かす。
- `runs.sh` と `pause.py`: `KOKA_LIB` に標準ライブラリの `lib` を渡し、GC を切り替えながら `bench.c` を動かす。`pause.py` は `GHCRTS=-S` の出力を集計し、`big.kk` も使う。
- `hang.c`、`delay.c`、`loop.py`、`hang.sh`: 停止の再現に使う。使い方は `hang.sh` の先頭にある。

```sh
cc -O1 bench.c -I"$LIB/include" -L"$LIB/lib/shared" -lpeghs -Wl,-rpath,"$LIB/lib/shared" -o bench
```

## 生の値

`runs.txt` は、1 行が 1 回の実行である。
先頭から、GHC の版、`GHCRTS` に渡した GC、計測の組、使い方（`lsp` か `batch`）が並び、その後に次の値が続く。

| 列 | 意味 |
| --- | --- |
| `bytes` | 入力の合計のバイト数 |
| `n` | 計測した解析の回数（`lsp`） |
| `p50`、`p95`、`p99`、`max` | 1 回の解析の経過時間（ms、`lsp`） |
| `cpu/req` | 1 回の解析の CPU 時間（ms、`lsp`）。全スレッドのユーザー時間とシステム時間の合計 |
| `out` | 返った CBOR の合計のバイト数（`batch`） |
| `wall`、`cpu` | 起動から終わりまでの経過時間と CPU 時間（ms、`batch`） |
| `rss` | プロセスの最大 RSS（MiB） |

計測の組の `r` は `runs.sh`、`w` は GC を交互に替えた計測、`x` と `y` はコピー、非移動、非移動、コピーの順に動かした計測である。
GHC 9.12.5 の `r2` は途中で打ち切ったので、最初の 1 行だけがある。

`pauses.txt` は、`-S` の出力にある全スレッドを止めた GC の時間を、入力と GC ごとにまとめる。
`elapsed` は経過時間、`cpu` は CPU 時間、`sync` は印付けの終わりの同期の経過時間であり、どれも単位は ms である。
`n` は回数、`med` は中央値、`max` は最大である。

`hangs.tsv` は、停止の再現の条件と、実行した回数、停止した回数を示す。
20 秒（`-A256k` の条件では 40 秒）を超えた実行を停止とみなした。
`GHCRTS` なしで遅延なしの 394 回では 25 秒を超えたものを停止とみなした。

`hang-samples/` は、`hangs.tsv` の停止 10 回の `sample` の記録から、呼び出しの木を抜き出したものである。
`a256_*` は `-A256k` の 2 回、`fdef_*` と `h910_*` は 2 ms の遅延を入れた 4 回ずつである。
