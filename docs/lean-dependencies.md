# peg-hs の Lean 証明の依存関係

- 基点のコミット `2dcc7bed552e22446c1db88c6d424b741dd58719`
- Lean 4.36.0
- 範囲 [root ADR 0131](adr/0131-separate-caught-and-uncaught-label-proof-obligations.md) の strict 認識におけるラベルの観測
- 更新日 2026-12-13

## 定義と公理

[StrictLabelObservation.lean](../verification/StrictLabelObservation.lean) の `Observation` は、
評価結果の `Reply` と、先読みが捕捉した送出の列 `caught` を持つ。
`Reply` は一致の終了位置、通常の失敗、呼び出し元に届いた送出のいずれかである。
`Catch` は送出の位置とサイトに加え、捕捉した先読みの種類と開始位置を保持する。

```lean
structure Observation where
  reply : Reply
  caught : List Catch
```

`compare` は同じ入力、開始位置、規則呼び出しの上限で、ラベルを残した文法と消した文法を評価する。
呼び出しの上限に達すると `none` を返す。
`acceptsAll` は終了位置が入力の末尾と一致する成功を表す。

## 確認した依存関係

次の実線は定義を参照する証明を示す。
三つの定理の推移的な公理依存は空であり、未証明の補題に依存する定理もない。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    none["なし"]
  end
  look["lookahead"]
  look --> escape["lookahead_does_not_throw"]
  look --> record["lookahead_records_catch"]
  look --> reply["lookahead_reply_of_throw_eq_failure"]
```

| 定理 | 確認した命題 |
| --- | --- |
| `lookahead_does_not_throw` | 先読みが外へ返す結果はラベルの送出にならない。 |
| `lookahead_records_catch` | 内部の送出を、捕捉した先読みの種類と開始位置とともに列の末尾へ加える。 |
| `lookahead_reply_of_throw_eq_failure` | 同じ先読みの内部で一方が送出し、もう一方が通常失敗する場合、先読みの外へ返る結果は一致する。 |

[局所検査](../verification/check-strict-label-observation.sh) は、境界例と三つの定理の公理依存を検査する。
[ランタイムの比較](../verification/StrictLabelObservationProbe.hs) は、同じ入力で公開の結果と停止させたラベルを確かめる。
先読みの内部で捕捉した位置とサイトは Lean の境界例で確かめる。
既存の [Audit.lean](../verification/Audit.lean) に新しいモジュールを登録した。

## 残る証明条件

対応の条件は三つの命題として宣言してある。
条件を満たすかは、ラベルを消去した版についても同じ文脈で評価して判断する。

| 命題 | 証明が要る条件 |
| --- | --- |
| `UncaughtErasesToFailure` | 指定したサイトの送出が入口まで届いたとき、消去版の入口も通常失敗する。捕捉履歴があっても、入口を停止させたサイトを使う。 |
| `CaughtLookaheadPreservesReply` | 指定したサイトの送出を先読みが捕捉したとき、消去版でも先読みが同じ結果を返す。消去した内部が通常失敗することを示せる場合は `lookahead_reply_of_throw_eq_failure` を使える。 |
| `CaughtEntryPreservesAcceptance` | 途中で捕捉があり、送出が入口まで届かないとき、消去後も入口全体の受理が一致する。先読みの外側にある選択や連接の評価との対応が要る。 |

[現行のラベル検査モデル](../verification/LabelCheckTheorems.lean) の `verdict_in_lookahead` は、
通常失敗が選択を抜けて先読みに到達する場合の検査結果を示す。
実装の比較では、直接の否定先読みでは警告がなく、先読み内部の別の選択肢で受理が変わる例と、送出が入口まで届いて受理が変わる例には警告が出る。
`%safe` は警告を抑えるため、警告がないことだけから証明条件は得られない。

A2 には、静的検査が扱う構文の評価文脈をこの観測へ写し、サイトごとの判定から上の条件を導く対応が残る。
繰り返し、文字クラス、意味述語、引数付き規則、左再帰を含む実装との対応は未確認である。
写像と証明の依存関係は [root ADR 0126](adr/0126-staged-parser-proofs.md) のレビュー対象である。
