# ADR 0136: 生成したパーサーを mimoid でコンパイルする経路を置く

Status: accepted-pending

## 文脈

[ADR 0113](0113-c-library-of-the-grammar-interpreter.md) の libpeghs は、文法をインタプリタで解く。
Emet はこの libpeghs でソースを解析しているが、言語サーバーの `didChange` は 4 KB の文書で約 200 ms かかり、Emet の予算 16 ms を大きく超えた（[Emet の調査の文書](https://github.com/tett23/emet/blob/main/docs/research/2026-12-14-lsp-didchange-after-peg-hs.md)）。
[ADR 0135](0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md) の改善を入れても約 96 ms 残る。
インタプリタの時間は入力の長さに比例し、1 バイトあたり約 50 µs かかる。

文法から生成した Haskell のパーサーは、インタプリタより速い。
`peg-hs parse` が生成してコンパイルしたパーサーを `-O2` で作り直すと、既定の RTS で、同じ入力をインタプリタの約 3 分の 1 の時間で解析した（下の表、インタプリタの時間は文法の読み込みを含む）。
しかし、GHC でコンパイルしたパーサーは GHC の実行時システムを要する。
Emet の静的な musl のビルドと wasm32 では libpeghs を使えず（[Emet ADR 0063](https://github.com/tett23/emet/blob/main/docs/adr/0063-parse-sources-with-peg-hs.md)）、同じ制約が GHC でコンパイルしたパーサーにも及ぶ。

リポジトリの持ち主は、2026-12-14 に、生成した Haskell のパーサーを [mimoid](https://github.com/tett23/mimoid) でコンパイルして Emet に組み込むと決めた。
mimoid は Rust で書いたコンパイラのバックエンドで、Haskell のコンパイラのコマンド（`mimoid-hs`）を持ち、musl と wasm32 を含む 7 つのターゲットに出力する。
持ち主は、今の mimoid が足りなくてもこの経路を使い、実際に使う経路で peg-hs と mimoid を速くすると決めた。

この ADR は、peg-hs の側でこの経路を置く。
生成したパーサーと peg-runtime を mimoid でコンパイルする手順、その出力の形、GHC の経路との一致の確かめ方を決める。
Emet への組み込みは [Emet ADR 0071](https://github.com/tett23/emet/blob/main/docs/adr/0071-embed-the-parser-compiled-by-mimoid.md) で決める。

## 調査した事項

調べたのは peg-hs `6643a4119444992d3e0ea0818041db06abeb0fe6`、mimoid `b620a21008682af91256ec03840c0c4cfae5c5f0` である。
mimoid の版は、Emet の `Cargo.toml` が固定する版と同じである。

### 生成したパーサーの速さ

`peg-hs parse --format cbor` は、生成したパーサーを `ghc --make -O0` でコンパイルし、`--ghc-arg` をその後ろに足す（`packages/peg-cli/app/Command/Parse.hs` の `build`）。
Emet の文法（`grammar/Emet.hpeg`）と 4,273 バイトの入力で、生成したパーサーを直接動かした時間は次のとおりだった。
時間はプロセスの起動と CBOR の書き出しを含む。

| パーサー | 4 KB（s） | 33 KB（s） | 割り当て（4 KB） |
| --- | ---: | ---: | ---: |
| インタプリタ（CLI、`-A64m`、文法の読み込みを含む） | 0.19 | 1.66 | 364 MB |
| 生成したパーサー、`-O0`、既定の RTS | 0.28 | 2.25 | 890 MB |
| 生成したパーサー、`-O2`、既定の RTS | 0.066 | 0.57 | 115 MB |
| 生成したパーサー、`-O2`、`-A64m` | 0.038 | 0.58 | 115 MB |

三つのパーサーの CBOR は同じバイト列だった。

### 生成したパーサーと peg-runtime が使う Haskell

`peg-hs gen grammar/Emet.hpeg` は 9,385 行のモジュールを作った。
このモジュールは `Prelude` と `Peg.Runtime.Internal` だけを読み込み、598 個の規則と 197 個の `newtype` を持つ。
`Peg.Runtime.Internal` の関数のうち、多く使われるのは `memo`、`choice`、`newTable`、`node`、`lit`、`repSlot` である。

peg-runtime は `array`、`base`、`bytestring`、`containers`、`text` に依存し、既定の言語は `GHC2021` である。
`src` の中では、`STRef`、`runST`、`Data.IntMap.Strict`、`Data.Map.Strict`、`Data.Set`、`Data.Array.Unboxed`、`Unsafe.Coerce.unsafeCoerce`、`GHC.Exts.Any`、`Data.Text.Internal`、`Data.Text.Array` を使う。

### mimoid の Haskell のコマンドでの試し

mimoid の `languages/haskell` を `cargo build --release` で作り、次を試した。

| 入力 | 結果 |
| --- | --- |
| `newtype`、`class`、`instance` を一つずつ持つ 5 行のプログラム | コンパイルでき、aarch64-apple-darwin で動いて期待どおり `3` を出した |
| `runST`、`newSTRef`、`modifySTRef'`、`readSTRef` を使う 6 行のプログラム | `unknown function 'newSTRef'` で失敗した |
| `peg-hs gen` が作った Emet のパーサー（9,385 行） | 構文エラーで失敗した。エラーの範囲はファイル全体で、1 行 1 列で報告された |
| peg-runtime の `Peg/Runtime/Internal.hs`（1,259 行） | 構文エラーで失敗した |

mimoid の Haskell のコマンドは、libpeghs と自前の文法（`languages/haskell/grammar/Haskell.hpeg`、378 行）でソースを解析する。
`IORef` のような関数は、名前で組み込みとして扱っている（`languages/haskell/src/lower.rs`）。
したがって、今の mimoid は、生成したパーサーも peg-runtime もコンパイルできない。

## 実装すること

### mimoid でコンパイルする手順

`scripts/build-mimoid-parser.sh` を置く。

```sh
sh scripts/build-mimoid-parser.sh GRAMMAR.hpeg OUT.mcor
```

このスクリプトは、次の順に処理する。

1. `peg-hs gen` で、文法から生成したモジュールを作る。
2. 文法ごとの束縛のモジュール（下の節）を作る。
3. 生成したモジュール、束縛のモジュール、peg-runtime の各モジュールを、`mimoid-hs --emit mcor` で一つの MCOR にする。
4. MCOR を `OUT.mcor` に書く。

MCOR は mimoid のターゲットによらない中間表現である。
ターゲットごとのコードは、MCOR から利用者が作る。
mimoid の版は、`scripts/build-mimoid-parser.sh` の中で一つに固定する。

### 入口のモジュール

peg-runtime に `Peg.Runtime.Entry` を足す。
このモジュールの `parseCborCst` は、生成したモジュールの `parseSyntaxRecover` と文法の種類の名前を受け取り、UTF-8 のバイト列から、[ADR 0135](0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md) の `PEGHS_CBOR_CST` と同じ CBOR を返す。
戻り値の符号（0、1、2）は `peghs_parse` と同じにする。
`parseSyntaxRecover` は `%syntax` を持つ文法にだけ生成されるので、この経路は `%syntax` を持つ文法に限る。

`parseCborCst` は文法によらない関数なので、文法ごとに束縛が要る。
`build-mimoid-parser.sh` は、生成したモジュールの `parseSyntaxRecover` と文法の種類の名前を `parseCborCst` に渡す束縛のモジュールを、文法ごとに生成する。
この束縛を MCOR の公開の関数 `peghs_parse_cbor_cst` として出す。
`mimoid-hs` には、公開の関数の名前を指定する手段が今は無い（mimoid の `languages/common/src/cli.rs` の使い方の表示）。
この手段は、下の「mimoid に足りないもの」に含める。

### GHC の経路との一致

`conformance/` に、mimoid でコンパイルしたパーサーと libpeghs を比べるテストを置く。
文法と入力の組は、`packages/peg-clib/test/` の組と、Emet の文法と `tests/fixtures/adr0063/` の記録とする。

CI に `mimoid-parser` のジョブを足す。
このジョブは、上の文法で `build-mimoid-parser.sh` を動かし、一致のテストを走らせる。
mimoid が生成したパーサーをコンパイルできるようになるまで、ジョブは結果を報告するだけで、プルリクエストを止めない。
ジョブを必須にするかは、ジョブが main で初めて通った後に、別の ADR で決める。

### mimoid に足りないもの

mimoid に足りないものは、mimoid のリポジトリで ADR か課題にする。
「調査した事項」で見つけたものは次のとおりである。

- 生成したパーサーと peg-runtime を、Haskell のコマンドの文法で解析できない（原因の箇所は未調査）。
- `Data.STRef` と `Control.Monad.ST` の関数が無い。
- peg-runtime が使う `containers`、`array`、`bytestring`、`text` のモジュールの実装が無い。
- `unsafeCoerce`、`GHC.Exts.Any`、`Data.Text.Internal`、`Data.Text.Array` のような GHC に固有のモジュールを扱えるか、未確認である。
- MCOR の公開の関数の名前を指定する手段が無い。

peg-runtime の側でも、GHC に固有のモジュール（`Unsafe.Coerce`、`GHC.Exts`、`Data.Text.Internal`、`Data.Text.Array`）を減らす。
減らす変更は、言語サーバーの予算（[ADR 0102](0102-judge-performance-budgets-in-ci.md) の `A3`）を満たし続ける範囲で行う。

### 計測

mimoid でコンパイルしたパーサーが動いた時点で、インタプリタ、GHC の `-O2`、mimoid の三つを、上の表と同じ入力で測り、`docs/benchmarks/` に記録する。

## 実装しないこと

- mimoid を peg-hs の依存に入れない。`build-mimoid-parser.sh` と CI のジョブだけが mimoid を使う。
- GHC でコンパイルしたパーサーを C のライブラリにして配る経路（`peg-hs ffi`）は、Emet の経路にしない。GHC の実行時システムの制約が残る。
- 生成器が Rust のコードを出す経路は採らない。[ADR 0113](0113-c-library-of-the-grammar-interpreter.md) が述べたとおり、解析の意味論が二つになる。
- `peg-hs parse` のコンパイルの経路の `-O0` は変えない。対話で使う経路では、コンパイルの時間を優先している。
- mimoid が足りない機能を、peg-hs の側で mimoid の Haskell に合わせた別の peg-runtime を作って避けることはしない。peg-runtime は一つに保つ。

## 型とデータ構造

`Peg.Runtime.Entry` の公開する関数は次のとおりとする。

```haskell
-- | Parse UTF-8 bytes with a parser generated with %syntax, into the CBOR of
-- PEGHS_CBOR_CST: 0 without syntax errors, 1 with them, 2 for invalid UTF-8.
parseCborCst
  :: (Text -> (SyntaxNode, [SyntaxError]))
  -> Text            -- ^ the name of the grammar kind, as in the JSON
  -> ByteString
  -> (Int, ByteString)
```

## 不変条件

- `I1`: 一致のテストの文法と入力のどの組でも、mimoid でコンパイルしたパーサーの `peghs_parse_cbor_cst` の値と戻り値は、同じ文法の libpeghs の `PEGHS_CBOR_CST` の値と戻り値と同じである。
- `I2`: `%syntax` を持つどの文法とどの入力でも、GHC でコンパイルした `parseCborCst` の値は、同じ文法の libpeghs の `PEGHS_CBOR_CST` の値と同じバイト列である。
- `I3`: `build-mimoid-parser.sh` は、同じ文法と同じ版から、同じバイト列の MCOR を作る。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空の入力 | libpeghs と同じ CBOR、戻り値 0 か 1 | I1, I2 |
| 構文エラーの無い入力 | libpeghs と同じ CBOR、戻り値 0 | I1, I2 |
| 構文エラーのある入力 | libpeghs と同じ CBOR、戻り値 1 | I1, I2 |
| UTF-8 でない入力 | libpeghs と同じエラーの値、戻り値 2 | I1, I2 |
| 同じ文法で 2 回作った MCOR | 同じバイト列 | I3 |

## 受けいれ条件

- `A1`: `mimoid-parser` のジョブが CI にあり、結果を報告する。
- `A2`: Emet の文法で、mimoid でコンパイルしたパーサーが I1 を満たす。この条件は、mimoid が足りない機能を足した後に満たす。
- `A3`: A2 を満たした時点で、三つのパーサーの計測を `docs/benchmarks/` に記録する。

## テスト設計

- `ADR 0136 I2: ...` は、シェルの試験 `scripts/test-entry-parity.sh` とする。`packages/peg-codegen/test/fixtures/` と `packages/peg-clib/test/grammars/` の文法のうち `%syntax` を持つものについて、`peg-hs gen` で生成したモジュールと束縛のモジュールを GHC でコンパイルし、同じ入力で libpeghs の `PEGHS_CBOR_CST`（`peg-hs parse --interpret --no-ast --format cbor`）と出力を比べる。peg-runtime の試験は peg-codegen に依存しないので、この試験は peg-runtime の試験に置かない。この試験は mimoid によらず今から通る。
- `conformance/` に `ADR 0136 I1: ...` を足す。`mimoid-parser` のジョブで走らせる。
- `ADR 0136 I3: ...` は、`build-mimoid-parser.sh` を同じ入力で 2 回動かし、出力を比べるシェルの試験とする。
- A1 は CI の定義を読んで確かめる。A2 と A3 は、`mimoid-parser` のジョブの結果と `docs/benchmarks/` の記録で確かめる。

## トレードオフ

mimoid の Haskell のコマンドを使うのは、持ち主の決定による。
別の道として、mimoid の調査で試した GHC の Core を読むプラグインがある（mimoid の `docs/research/six-language-e2e-pass-rates.md`）。
プラグインなら GHC の型検査と `text` や `containers` の実装を使えるが、ビルドに GHC が要り、mimoid のリポジトリにそのコードは無い。
この ADR は Haskell のコマンドを使い、プラグインの道は採らない。

mimoid が生成したパーサーをコンパイルできるようになるまで、この経路は動かない。
その間、Emet は libpeghs で解析し、言語サーバーの予算は Emet の側の使い回し（[Emet ADR 0072](https://github.com/tett23/emet/blob/main/docs/adr/0072-reuse-parses-of-top-level-declarations-in-the-language-server.md)）で満たす。
mimoid でコンパイルしたパーサーが GHC の `-O2` より遅い可能性もある。
その場合も経路は残し、計測をもとに mimoid と peg-runtime を速くする。

## 参考文献

- [Emet の調査の文書: peg-hs に切り替えた後の LSP didChange の遅さ](https://github.com/tett23/emet/blob/main/docs/research/2026-12-14-lsp-didchange-after-peg-hs.md)
- mimoid `b620a21`、`README.md`（第 1 級のターゲット）、`docs/specifications.md`（`--emit` と MCOR）、`languages/haskell/`
