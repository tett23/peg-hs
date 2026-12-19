# ロードマップ

今の振る舞いは[仕様書](specifications.md)に書き、このロードマップにはリポジトリにまだ無いものだけを書く。
この文書では、リリースの予定、今後扱う事項、および課題にしなかった事項をまとめる。
どの項目も着手するときに個別の ADR を作成し、実装を終えたらこの文書から項目を消して振る舞いを[仕様書](specifications.md)に書く。

## リリースの予定

次のリリース時期は未定であり、ここに書く予定は今後の開発状況に応じて変わりうる。
配布形態とバージョンの付け方は、[仕様書の配布と版の節](specifications.md#distribution-and-versions)に従う。

## 扱う事項

- **mimoid によるパーサのコンパイルの CI 必須化**：[ADR 0136](adr/0136-compile-generated-parsers-with-mimoid.md)、[ADR 0153](adr/0153-switch-entry-to-direct-cbor-and-bump-mimoid.md)、および [ADR 0155](adr/0155-bump-mimoid-pin-to-1a5382d.md) により、`mimoid` `1a5382d5de3ea2524eae9316a2e36bf46745b841` で `Peg/Runtime/Cbor/Direct.hs` を含むコンパイル経路が動作する。CI の `mimoid-parser` ジョブの `continue-on-error: true` を外す判断は、`main` での安定を確認した後に別 ADR で行う。
- **Stop-the-World GC を起こさない実行系へのコード生成**：通常の GHC ランタイムシステムでは Gen 0 などの Stop-the-World（STW）を完全に無くせないため（[調査記録](research/2026-12-16-zero-stw-parsing.md)）、[ADR 0136](adr/0136-compile-generated-parsers-with-mimoid.md) に基づく `mimoid` へのコンパイル拡張または `peg-codegen` からの C もしくは Rust アリーナコード生成により、STW GC なしでパースと CBOR 出力を実行できるようにする。着手時に個別の ADR を作成する。

## 課題にしなかった事項

- **GHC 内でのオフヒープおよび Linear Haskell による全面書き換え**：[ADR 0136](adr/0136-compile-generated-parsers-with-mimoid.md) とネイティブコード生成を優先するため、当面は扱わない（[調査記録](research/2026-12-16-zero-stw-parsing.md)）。扱う必要が出たら新しい ADR で決め直す。
