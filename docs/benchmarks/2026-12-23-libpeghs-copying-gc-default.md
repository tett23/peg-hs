# コピー GC を既定にした libpeghs の停止の確認（2026-12-23）

この記録は、[ADR 0158](../adr/0158-default-libpeghs-to-the-copying-gc.md) の A3 を確かめた条件と、[生の値](./2026-12-23-libpeghs-copying-gc-default/)の読み方を示す。
`GHCRTS` なしの 281 回では停止がなく、`GHCRTS=--nonmoving-gc` では 13 回のうち 4 回が停止した。

## 環境

- 機械: Apple M1 Max（10 コア、メモリー 64 GiB）、macOS 27.0。
- 負荷: ほかの作業が動いており、1 分間のロードアベレージは 359 から 510 だった。
- `libpeghs`: peg-hs `71b7be8` の `packages/peg-clib` を、GHC 9.10.3 の `scripts/build-peghs.sh` で作った。`peg-runtime`、`peg-grammar`、`peg-lsp` は、ソースが同じ peg-hs `758ba17` の既存のビルドを使った。計測には動的ライブラリを使った。

## 手順

[前の計測](./2026-12-23-libpeghs-gc.md)の `hang.sh` を、既定の 2 ms の遅延で、次の順に続けて動かした。
`KOKA` には mimoid `c6a258e` の `languages/koka` を渡した。
使う文法と標準ライブラリは、前の計測で使った mimoid `4a9596f` のものと同じである。

```sh
env -u GHCRTS hang.sh LIBPEGHS 420 WORKDIR1
GHCRTS=--nonmoving-gc hang.sh LIBPEGHS 420 WORKDIR2
```

`loop.py` は、停止が 3 回に達すると新しい実行を始めない。
そのため、二つ目は 420 秒を待たずに終わった。

## 生の値

`hangs.tsv` は、条件ごとの実行の回数と停止の回数を示す。
`hangs` は、20 秒を超え、`sample` の記録で `updateRemembSetPushStack` にいるスレッドがあった実行の数である。
`other_timeouts` は、20 秒を超えたそのほかの実行の数である。
停止しなかった実行の最長の時間は、`GHCRTS` なしで 7.15 秒、`--nonmoving-gc` で 2.23 秒だった。

`hang-samples/` は、停止した 4 回の `sample` の記録から、呼び出しの木を抜き出したものである。
