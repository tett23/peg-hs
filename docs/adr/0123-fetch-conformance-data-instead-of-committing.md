# ADR 0123: 適合性テストの上流のデータをコミットせずに取得する

Status: accepted-pending

## 文脈

適合性テストは、上流のテストスイートや仕様の例を入力に使う。
JSON、CommonMark、Lua、TOML のデータは、[ADR 0010](0010-json-conformance.md)、[ADR 0011](0011-commonmark-expressiveness-probe.md)、[ADR 0022](0022-lua-conformance.md)、[ADR 0023](0023-toml-conformance.md) の決定で、`conformance/data/` にコミットしてある。
その後に足した 6 つの言語 ([ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md)) は、上流のデータをコミットせず、`scripts/fetch-conformance.sh` で取得し、CI でキャッシュしている。

メンテナーは、2026-12-09 に、上流のサンプルのコードをリポジトリにコミットしないと決めた。
取得してから使い、CI ではキャッシュする。
この ADR は、残っている 4 つのデータを、6 つの言語と同じ取得の仕組みに移す。

## 調査した事項

調べたブランチは `conformance-languages` のコミット 50dc7e2 である。

### コミットしてあるデータと、それを決めた ADR

| ディレクトリ | ファイル数 | 決めた行 |
| --- | --- | --- |
| `conformance/data/JSONTestSuite/` | 320 | [ADR 0010](0010-json-conformance.md):46「JSONTestSuite の `test_parsing/` を `conformance/data/JSONTestSuite/` に取り込む」 |
| `conformance/data/commonmark-spec-0.31.2/` | 3 | [ADR 0011](0011-commonmark-expressiveness-probe.md):53「仕様 0.31.2 の `spec.txt` を `conformance/data/commonmark-spec-0.31.2/` に取り込み」 |
| `conformance/data/lua-5.5.1-tests/` | 36 | [ADR 0022](0022-lua-conformance.md):56「テストスイートを `conformance/data/lua-5.5.1-tests/` に取り込む」 |
| `conformance/data/toml-test/` | 898 | [ADR 0023](0023-toml-conformance.md):47「`files-toml-1.1.0` に載っているファイルと…`.json` を `conformance/data/toml-test/` に取り込む」 |
| `conformance/data/whatwg-entities/` | 3 | [ADR 0011](0011-commonmark-expressiveness-probe.md):42「WHATWG の `entities.json` (CC BY 4.0) を取り込み」 |

各ディレクトリには、上流のファイルのほかに `SOURCE` と `LICENSE` がある。

### 上流のアーカイブと、コミットしてあるファイルの比較

GitHub のアーカイブ (`https://github.com/OWNER/REPO/archive/COMMIT.tar.gz`) を取得し、`shasum -a 256` で SHA-256 を計った。
展開した中身を、コミットしてあるファイルと `diff -r` と `cmp` で比べた。

| データ | 上流 | コミット | アーカイブの SHA-256 | 比較の結果 |
| --- | --- | --- | --- | --- |
| JSON | nst/JSONTestSuite | 1ef36fa01286573e846ac449e8683f8833c5b26a | 32ab2fb37cc26679dbd9164dbb7053bcef10134643d53cb0cef45de7680dcdcc | `test_parsing/` の 318 ファイルが全て同じ |
| TOML | toml-lang/toml-test (v2.2.0) | ce08da1ddb075d1c7596d663c7fcba9a2ae02c5c | 0c911f284b19e80300e8905fd4bbb332729a41120b2da79ff206bf5c47809240 | `SOURCE` と `LICENSE` を除く 896 ファイル (`files-toml-1.1.0` の 895 行とその一覧) が、アーカイブの `tests/` の下の同じパスのファイルと全て同じ。`LICENSE` はアーカイブの直下のものと同じ |
| CommonMark | commonmark/commonmark-spec (0.31.2) | 9103e341a973013013bb1a80e13567007c5cef6f | ff2a2dfbda6132fb6ae619f09e22a783f652a9f439eb413e13bc7d2154fa8e63 | `spec.txt` が同じ |

CommonMark のコミットは、`git ls-remote https://github.com/commonmark/commonmark-spec 'refs/tags/0.31.2*'` で引いた。

Lua のテストは、GitHub ではなく `https://www.lua.org/tests/lua-5.5.1-tests.tar.gz` にある。
このアーカイブの SHA-256 は、`SOURCE` に書いてある値 (da07b543872dc0bb2ff12aabd0c248578d78df3eb6b67efdc537a46d455c7f31) と一致した。
アーカイブの 34 の `.lua` は、コミットしてあるものと全て同じだった。
アーカイブには、ほかに C のソース (`libs/`、`ltests/`) がある。

### 今の取得のスクリプトにできないこと

`scripts/fetch-conformance.sh` は、GitHub のリポジトリしか扱わない。

- `repository` が `https://github.com/OWNER/REPO` でなければ、終了コード 1 で終わる (fetch-conformance.sh:88-95)。
- アーカイブの URL は `https://codeload.github.com/$slug/tar.gz/$commit` に決まっている (fetch-conformance.sh:134)。
- `--all` を付けなければ、`conformance/<言語>/manifest.tsv` の 1 列目のパスと `license-files` だけを展開する。`manifest.tsv` が無ければ終了コード 1 で終わる (fetch-conformance.sh:147-150、:161-166、:182-187)。
- 取得したファイルは、`conformance/data/<言語>/` に置く (fetch-conformance.sh:156-190)。

### データを読むもの

データを読むものと、データが無いときの振る舞いは次のとおりである。
振る舞いは、コードを読んで判断した。

| 読むもの | 読むデータ | 無いとき |
| --- | --- | --- |
| `conformance/test/JsonMain.hs:114`、`TomlMain.hs:33`、`LuaMain.hs:30`、`CommonMarkMain.hs:101` | 4 つ全て | 例外で失敗する |
| `conformance/bench-main/BenchMain.hs:78`、`:83` | CommonMark、Lua | 失敗する |
| `scripts/lsp-measure.sh:44-47` (BenchMain を動かす) | CommonMark、Lua | 失敗する |
| `scripts/conformance-peghs.sh:42-48` | TOML、Lua | 失敗する |
| `packages/peg-codegen/test/Fuzz.hs:242-244` ([ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md) の種) | JSON、Lua、TOML | 種が空になり、何も言わずに通る |
| `packages/peg-cli/test/Main.hs:1516` | JSON | 「skipped」と書いて通る |
| `conformance/lua/golden/regen.sh:11` (手で動かす) | Lua | 失敗する |
| `scripts/gen-entities.py:9` (手で動かす) | WHATWG | 失敗する |

CI では、次のジョブがデータを読む。

- `test` の `conformance` の群 (ci.yml:162-168)
- `peghs` (ci.yml:527-535)
- `fuzz` (ci.yml:257) と `nightly-fuzz.yml`
- `lsp-latency` (ci.yml:751) と `lsp-latency.yml`。`lsp-latency` は、ベースのコミットを別の worktree (`$RUNNER_TEMP/base`) でも計る (ci.yml:785、:800-804)。
- `test` の `packages` の群 (ci.yml:169-175)。peg-cli のテストが JSON を読む。

これらのジョブに、`fetch-conformance.sh` を呼ぶステップは無い。
今それを呼んでキャッシュするのは、`conformance-languages` のジョブだけである (ci.yml:639-648)。

`scripts/lsp-monitor-changes.mjs:8` は、`conformance/` の下の変更を、性能の計測を動かすきっかけにする。
そのテスト (`lsp-monitor-changes.test.mjs:20-21`) は、`conformance/data/commonmark-spec-0.31.2/spec.txt` と `conformance/data/lua-5.5.1-tests/strings.lua` をきっかけの例に挙げる。

### 配布物

4 つのデータは、配布物に入らない。

- `cabal sdist` の対象は、peg-runtime、peg-grammar、peg-codegen、peg-lsp、peg-cli、peg-hooks だけである (ci.yml:354、release.yml:62)。peg-conformance は入らない。
- どの `.cabal` も、`extra-source-files` と `data-files` で `conformance/data/` を指さない。
- `scripts/pack-editors.sh` は `editors/` だけを写す。

### 上流のコピーでないもの

次のものは、このリポジトリで書いた入力か、参照実装の出力である。

- `conformance/commonmark/tabs/`: [ADR 0018](0018-tab-partial-consumption.md) の入力と、commonmark.js の出力 (`tabs/SOURCE:1-3`)。
- `conformance/<言語>/cases/`: [ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) から 0120 の不変条件を確かめる入力。
- `conformance/lua/golden/`: このリポジトリのスクリプトと、参照実装の出力。`mutations.tsv` は変異の位置と判定だけを持つ ([ADR 0022](0022-lua-conformance.md):98)。

### WHATWG の文字参照の表

`entities.json` は、テストの入力ではない。
`scripts/gen-entities.py` が、コミットしてある `conformance/commonmark/Conformance/CommonMark/Entities.hs` を作り直すときだけ読む。
ビルドとテストは、`entities.json` を読まない。

`https://html.spec.whatwg.org/entities.json` には版が無い。
2026-12-09 に取得したものは、コミットしてあるものと `cmp` で同じだった。

## 実装すること

### 取得のスクリプトを広げる

`scripts/fetch-conformance.sh` の `SOURCE` に、次の二つのキーを足す。

- `url=`: GitHub でないアーカイブの URL。`repository` と `commit` の代わりに書き、`sha256` を必ず添える。キャッシュには、URL の最後の名前で置く。
- `include=`: 展開するパスを、空白で区切って書く。

展開するものは、次の順で決める。

1. `--all` を付けたときは、アーカイブの全体。
2. `manifest.tsv` があれば、その 1 列目のパスと `license-files`。
3. `include` があれば、そのパスと `license-files`。
4. どれも無ければ、アーカイブの全体。

`url` は、`repository`、`commit`、`tree` と一緒に書けない。一緒に書いた `SOURCE` では、終了コード 1 で終わる。

`license-files` は、書かなくてもよいキーにする。
取得したファイルは配布しないので、ライセンスのファイルを取り出すことは要らない。

### 4 つのデータを取得に移す

4 つのデータの `SOURCE` を、`conformance/<言語>/SOURCE` に `KEY=VALUE` の形で置く。
言語の名前は `json`、`toml`、`lua`、`commonmark` とし、データは `conformance/data/<言語>/` に置く。

| 言語 | 取得元 | `include` |
| --- | --- | --- |
| `json` | nst/JSONTestSuite 1ef36fa0… | `test_parsing` |
| `toml` | toml-lang/toml-test ce08da1d… | `tests` |
| `lua` | `url=https://www.lua.org/tests/lua-5.5.1-tests.tar.gz` | 書かない (全体。`libs/` と `ltests/` の C のソースも展開する) |
| `commonmark` | commonmark/commonmark-spec 9103e341… | `spec.txt` |

SHA-256 は、調査した事項の表の値を書く。

Lua のデータを読むもの (`LuaMain.hs`、`BenchMain.hs`、`conformance-peghs.sh`、`Fuzz.hs`、`regen.sh`) は、`.lua` のファイルだけを読む。今そうなっていないものは直す。[ADR 0022](0022-lua-conformance.md) が取り込まなかった C のソースは、展開しても入力にならない。

TOML の種 (`Fuzz.hs:244`) は、`tests/files-toml-1.1.0` に載っている `.toml` だけにする。`tests` には TOML 1.0.0 だけのファイルもあり、全てを種にすると [ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md) の種の集合が変わるためである。

読むものは、新しいパスを読むように直す。

- `conformance/test/*.hs`、`BenchMain.hs`、`conformance-peghs.sh`、`lsp-measure.sh`、`Fuzz.hs`、`peg-cli` のテスト、`conformance/lua/golden/regen.sh`。
- TOML は、アーカイブの `tests/` を `include` で取るので、`files-toml-1.1.0` は `conformance/data/toml/tests/files-toml-1.1.0` になる。

4 つの古いディレクトリ (`conformance/data/JSONTestSuite/`、`toml-test/`、`lua-5.5.1-tests/`、`commonmark-spec-0.31.2/`) は、リポジトリから消す。
`.gitignore` に `conformance/data/*` と `!conformance/data/whatwg-entities/` を書き、6 つの言語の行はこの二行にまとめる。

### Fuzzing の種が無いとき

`Fuzz.hs` の `inputSeedSources` の 3 つのディレクトリ (JSON、Lua、TOML) のどれかが無ければ、`Fuzz.hs` は取得のコマンドを書いて失敗する。
今の `Fuzz.hs:247-249` は、ソースのアーカイブのようにファイルが無いときに種を外す方針だが、この方針をやめる。
[ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md) の種は、取得したデータを含めて決まっているので、種が空のまま通ると、fuzzing が弱まったことに気づけない。

### CI

データを読む次のジョブは、テストの前に `scripts/fetch-conformance.sh <言語>` を動かす。

- `test` の `conformance` の群: `json`、`toml`、`lua`、`commonmark`
- `test` の `packages` の群: `json`
- `peghs`: `toml`、`lua`、`commonmark`
- `fuzz` と `nightly-fuzz.yml`: `json`、`toml`、`lua`
- `lsp-latency` と `lsp-latency.yml`: `lua`、`commonmark`。`lsp-latency` は、ベースの worktree でも取得する。ベースの計測は失敗しても続く (ci.yml:802) ので、取得しないと、ベースを計れなかったことに気づきにくい。

キャッシュは `~/.cache/peg-hs-conformance` に置く。
鍵は、ジョブが取得する言語の `SOURCE` の `hashFiles` とする。

`scripts/lsp-monitor-changes.mjs` は、すでに `conformance/` の下の変更を計測のきっかけにしているので、変えない。
そのテスト (`lsp-monitor-changes.test.mjs:20-21`) の例は、`conformance/lua/SOURCE` と `conformance/commonmark/SOURCE` に替える。

`scripts/ci-changes.mjs` の判定は、`conformance/` の下の変更を見るので、変えない。`conformance/json/SOURCE` の変更でも 6 つの言語のジョブが動くが、害は無い。

### 文書

- README.md と README.ja.md の「`conformance/data/` のデータは各ディレクトリの LICENSE に従う」を、取得して使うことと、各 `SOURCE` に上流とライセンスを書くことに直す。
- CONTRIBUTING.md と CONTRIBUTING.ja.md の「`conformance/data/` は変更しない」を、取得の手順 (`scripts/fetch-conformance.sh <言語>`) に直す。
- CONTRIBUTING.md と CONTRIBUTING.ja.md の、CommonMark のテストを手で動かす手順、CI の説明、ベンチマークの節に、先に取得することを書く。
- 仕様書の二つの版の、適合性テストのデータの記述と、`fetch-conformance.sh` の説明 (specifications.md:792、specifications.ja.md:795) に、`url` と `include` を書く。
- `.gitattributes` の `conformance/data/** -text` は、WHATWG のために残す。

## 実装しないこと

- WHATWG の `entities.json` は、コミットしたまま残す。テストの入力ではなく、コミットしてある表を作り直すための入力であり、版の無い URL からは同じものを取れる保証が無い。
- Git の履歴から、過去のコミットのデータを消さない。main の履歴を書き換えないためである。
- 6 つの言語の取得の仕組み ([ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md)) は変えない。`url`、`include` を足すだけで、今の `SOURCE` はそのまま動く。
- `conformance/commonmark/tabs/`、`conformance/<言語>/cases/`、`conformance/lua/golden/` は、上流のコピーではないので、そのまま残す。

## 不変条件

- I1: `git ls-files conformance/data` は、`conformance/data/whatwg-entities/` の下のパスだけを返す。
- I2: `url` を持つ `SOURCE` で、アーカイブの SHA-256 が `sha256` と違えば、スクリプトはアーカイブを消し、`conformance/data/` に何も書かずに終了コード 1 で終わる。
- I3: `manifest.tsv` が無く、`include` を持つ `SOURCE` では、`conformance/data/<言語>/` のファイルは、`include` のパスの下のものと `license-files` (書いたときだけ) である。`include` のパスがアーカイブに無ければ、終了コード 1 で終わり、`conformance/data/<言語>/` は前のままである。
- I4: `manifest.tsv` も `include` も無い `SOURCE` では、アーカイブの全てのファイルを、一番上のディレクトリを除いて展開する。
- I5: `Fuzz.hs` は、`inputSeedSources` の 3 つのディレクトリのどれかが無ければ失敗する。
- I6: `url` と、`repository`、`commit`、`tree` のどれかを両方持つ `SOURCE` では、スクリプトは何も取得せずに終了コード 1 で終わる。

境界の入力は次のとおりである。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| `url` と正しい `sha256` | 展開して終了コード 0 | I2 |
| `url` と、一文字違う `sha256` | 終了コード 1、`conformance/data/` は前のまま | I2 |
| `url` と `repository` の両方 | 終了コード 1 | I6 |
| `include` にファイルを一つ | そのファイルだけ | I3 |
| `include` にディレクトリを一つ | その下の全て | I3 |
| `include` にアーカイブに無いパス | 終了コード 1 | I3 |
| `manifest.tsv` も `include` も無い | アーカイブの全て | I4 |
| `license-files` を書かない | 終了コード 0 | I3 |
| 種のディレクトリが一つ無い | `fuzz` のテストが失敗する | I5 |
| `manifest.tsv` と `include` の両方 | `manifest.tsv` のパスだけ | I3 |

## 受けいれ条件

- A1: CI の全てのジョブが、4 つの古いディレクトリを消したコミットで通る。
- A2: 取得した 4 つのデータが、消す前のコミットのファイルと同じである。`json` は 318、`toml` は `SOURCE` と `LICENSE` を除く 896 の、`lua` は 34 の、`commonmark` は `spec.txt` の、それぞれ同じパスのファイルを比べる。手で確かめ、結果をプルリクエストに書く。
- A3: 4 つのデータの適合性テストの数 (通った入力の数) が、移す前の CI のランと同じである。
- A4: キャッシュが当たったランで、取得のステップがネットワークに出ない。ランのログで、`curl` が動いていないことを手で確かめる。

## テスト設計

- T1 (I2、I3、I4、I6): `scripts/fetch-conformance.test.mjs` で、テストの中で作ったアーカイブを `file://` の URL で渡し、境界の表の入力を確かめる。テストの名前は `ADR 0123 I2: ...` の形にする。
- T2 (I1): `scripts/ci-changes.test.mjs` と同じ形の `node --test` のテストで、`git ls-files conformance/data` を確かめる。テストの名前は `ADR 0123 I1: ...` とする。
- T3 (I5): `Fuzz.hs` の種を集める関数に、無いディレクトリを渡すテストを書く。名前は `ADR 0123 I5: ...` とする。
- T4 (A2): 実装のプルリクエストで、消す前のコミットを別の worktree に取り出し、取得したデータと `diff -r` で比べる。
- T5 (A3): 移す前の main の CI のランと、移した後のランの、4 つの適合性テストの出力の数を比べる。
- T6 (A4): キャッシュが当たった二回目のランのログを読む。

テストを先に書き、今のスクリプトで失敗することを確かめてから実装する。

## トレードオフ

- データをコミットしないので、CI は、キャッシュが外れたときに GitHub と www.lua.org に頼る。SHA-256 で、同じファイルを読むことは保つ。
- 手元で適合性テストを動かす前に、`scripts/fetch-conformance.sh <言語>` を動かす手間が増える。取得していない手元では、`cabal test all` の fuzzing のテストも失敗する (I5)。
- WHATWG の `entities.json` だけはコミットに残るので、`conformance/data/` の中に、取得するものとコミットするものが混ざる。`.gitignore` の例外の行で分ける。

## 参考文献

- [ADR 0010](0010-json-conformance.md)、[ADR 0011](0011-commonmark-expressiveness-probe.md)、[ADR 0022](0022-lua-conformance.md)、[ADR 0023](0023-toml-conformance.md)、[ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md)、[ADR 0121](0121-fuzzing-of-grammar-loading-and-the-interpreter.md)
- [nst/JSONTestSuite](https://github.com/nst/JSONTestSuite)
- [toml-lang/toml-test](https://github.com/toml-lang/toml-test)
- [commonmark/commonmark-spec](https://github.com/commonmark/commonmark-spec)
- [Lua 5.5 test suite](https://www.lua.org/tests/)
