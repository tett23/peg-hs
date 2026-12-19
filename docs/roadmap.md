# ロードマップ

今の振る舞いは[仕様書](specifications.md)に書き、このロードマップにはリポジトリにまだ無いものだけを書く。
この文書では、リリースの予定、今後扱う事項、および課題にしなかった事項をまとめる。
どの項目も着手するときに個別の ADR を作成し、実装を終えたらこの文書から項目を消して振る舞いを[仕様書](specifications.md)に書く。

## リリースの予定

次のリリース時期は未定であり、ここに書く予定は今後の開発状況に応じて変わりうる。
配布形態とバージョンの付け方は、[仕様書の配布と版の節](specifications.md#distribution-and-versions)に従う。

## 扱う事項

- **mimoid によるパーサのコンパイルの CI 必須化**：[ADR 0136](adr/0136-compile-generated-parsers-with-mimoid.md)、[ADR 0153](adr/0153-switch-entry-to-direct-cbor-and-bump-mimoid.md)、および [ADR 0155](adr/0155-bump-mimoid-pin-to-1a5382d.md) により、`mimoid` `1a5382d5de3ea2524eae9316a2e36bf46745b841` で `Peg/Runtime/Cbor/Direct.hs` を含むコンパイル経路が動作する。CI の `mimoid-parser` ジョブの `continue-on-error: true` を外す判断は、`main` での安定を確認した後に別 ADR で行う。
- **アリーナ方式 Rust コード生成の残課題**：[ADR 0154](adr/0154-arena-backed-c-or-rust-codegen.md) の Phase 1 MVP（`peg-hs gen --target rust` による `#![forbid(unsafe_code)]`、`std` のみ、`PEGHS_CBOR_CST` 出力）は実装済みであり、今後の段階では `scripts/test-entry-parity.sh --rust` および CI ジョブの追加、初回実測に基づく性能予算 ADR の策定、引数付き規則や述語や AST 評価、C11 バックエンドと公開 C ABI の設計、ならびに Lean 4 形式検証の拡張を扱う。

## 課題にしなかった事項

- **GHC 内でのオフヒープおよび Linear Haskell による全面書き換え**：[ADR 0136](adr/0136-compile-generated-parsers-with-mimoid.md) とネイティブコード生成を優先するため、当面は扱わない（[調査記録](research/2026-12-16-zero-stw-parsing.md)）。扱う必要が出たら新しい ADR で決め直す。
