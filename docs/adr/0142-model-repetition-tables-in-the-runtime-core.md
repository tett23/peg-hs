# ADR 0142: 実行時の中核のモデルに、繰り返しの表を足す

Status: accepted-pending

## 文脈

[ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md) の検査は、生成した自己ホストのパーサ `Peg.Grammar.SelfHosted` を Lean に翻訳し、実行時の中核のモデル (`verification/RuntimeCore.lean`) の上で、その値の定理を証明する。
同じパーサの規則の本体は、別の抽出器でも読み、厳密なファイルのパーサのモデルとして証明する。
[ADR 0122](0122-memoise-repetitions.md) は、繰り返しの接尾辞を位置ごとにメモ化する実行時の関数と表を足し、生成するパーサはそれを使うようになった。
モデル、翻訳器、抽出器はこの表と関数を持たないので、二つの経路の検査が止まる。
実行時のモデルに型と定理を足し、値の定理の命題を変える変更なので、ここで決める。

## 調査した事項

### 生成したパーサが使うもの

8f0276c (2026-12-09、[ADR 0122](0122-memoise-repetitions.md) の実装) から、`packages/peg-grammar/src/Peg/Grammar/SelfHosted.hs` は次のものを使う。
数は今の main (e9b04f8) で数えた。

- 型: `PegRt.RepTable` 23 (ストアの欄、例 :122 `peg'rep'File'1 :: PegRt.RepTable peg's`)、`PegRt.RepArgTable` 4
- 関数: `newRepTable` 23、`repSlot` 23、`newRepArgTable` 4、`repArgSlot` 4、`manyMemo` 8、`skipManyMemo` 19

27 の表は、それぞれ一つの `manyMemo` か `skipManyMemo` だけが使う。
`many1Memo`、`skipMany1Memo`、メモ化しない形の `iteration` は使っていない。
`PegRt.many ` と `PegRt.skipMany ` の字句は、もう現れない。

### 実行時の定義

`packages/peg-runtime/src/Peg/Runtime/Internal.hs` で、表は値の型を持たない。

- `newtype RepTable s = RepTable (STRef s (IntMap (Entry Any)))` (:990)
- `newtype RepArgTable s k = RepArgTable (STRef s (IntMap (Map k (Entry Any))))` (:994)

注釈 (:986-989) は、生成器が型を書かずに済むように型を記録しない、一つの表は一つの繰り返しだけが使う、と書く。
`RepSlot` (:1006-1010) は表の引き方、入れ方、消し方の組で、`repSlot` と `repArgSlot` (:1013-1028) が作る。
`suffixes` (:1037-1063) は、`cfgMemo` が切れていればメモ化しない形 (`many (iteration name p)` など) を動かす。
入っていれば、スロットを引き、無ければ `evalBody` で接尾辞を評価して入れ、成長のループが捨てられるように `logUndo` に記録する。
接尾辞は、局所の `suffix` と `step` が互いを呼ぶ再帰で、`step` は `saveErrors` と `restoreErrors` を使い、ラベルの送出はそのまま返す。
値を出し入れするところで `unsafeCoerce` を使う (:1060-1063)。
`manyMemo` と `skipManyMemo` は `suffixes` を `(:) []` と `(\_ _ -> ()) ()` で使う (:1080-1090)。

### 値の定理の経路

`RuntimeCore.lean:216-220` は、手で書いた語彙として、型つきの `Table σ α` と `ArgTable σ κ α` を持つ。
`ExtractRuntimeCore.hs` は、`Internal.hs` の関数を訳し、型の宣言を RuntimeCore の書き直しと照らす (:79-111)。
`RuntimeCoreProof.lean:108-113` の `memo_outcome` は、`Strict c`、`BodySpec`、`StoreOnly`、`w.logs = []` と、エラーの切片が空の項目を前提に、`memo` が同じ結果を返すことを述べる。
翻訳器 `verification/TranslateHaskell.hs` は、実行時の型を `runtimeType` (:530-538) で、関数を `runtimeFunctions` (:540-544) と `runtimeName` で `HsPegRt.<名前>` に写し、その定義は `HsPegRuntime.lean` にある (`memo` と `memoArg` の包みは :55-57)。
翻訳器は型検査した木を読み、式の型を集めている (:1683 `tcBinds, tcAll`、:1732 `collectTc`、:1472 `varType`)。
`RepTable` が表に無いので、翻訳は `unsupported: the runtime type RepTable outside the table` で止まる。
翻訳の根は `peg'rule'File` で (`check-translate-selfhosted.sh:74`)、ストアを作る関数は翻訳しない。

`SelfHostedTranslatedProof.lean:73-82` の `invariant1_translated_file_value` は、`File` の本体に `HsPegRt.many (peg'rule'TopItem fuel)` があることを `rfl` で述べる。
今の `File` は `PegRt.manyMemo (PegRt.repSlot PegPrelude.. peg'rep'File'1) "File*1" (peg'rule'TopItem)` (`SelfHosted.hs:426`) なので、この命題は成り立たない。

### 厳密なファイルのパーサの経路

`check.sh:140` が呼ぶ `check-strict-file.sh` は、`ExtractSelfHostedFile.hs` で規則の本体を抽出する。
抽出器は `"PegRt.many"` と `"PegRt.skipMany"` の字句を待つ (:40,84,327) ので、今のソースでは `unsupported or missing generated rule File` で止まる。
その上の `SelfHostedRuntime.lean` (前提 R7、注釈 :16-18 で繰り返しを `manyGo` と `skipManyGo` のループとする) と `SelfHostedMemo.lean` も通らない。

## 実装すること

### 型つきの表を語彙に置く

`RuntimeCore.lean` に、値の型を引数に持つ `RepTable σ α := Ref σ (IntMap (Entry α))` と `RepArgTable σ κ α := Ref σ (IntMap (Map κ (Entry α)))` を手で置く。
Haskell の `Entry Any` と `unsafeCoerce` は、モデルでは型つきの項目として扱う。
これは、注釈の「一つの表は一つの繰り返しだけが使う」を、型で表すことに当たる。
引数の数が Haskell と違うので、`ExtractRuntimeCore.hs` の型の照合には入れず、照合しない理由を語彙の注釈に書く。

### 表の値の型を、型検査の結果から決める

翻訳器は、ストアの欄が `RepTable` か `RepArgTable` のとき、その欄を使う唯一の `manyMemo` か `skipManyMemo` の呼び出しを探し、値の型を決める。
`manyMemo` では、型検査の結果の引数の型 `P r s a` から `List a` に、`skipManyMemo` では `Unit` にする。
欄を使う呼び出しが無いか二つ以上あれば、翻訳器は止まる。
欄の宣言を訳すところ (`leanType` を呼ぶところ) で、欄の名前から値の型を引けるように渡す。

### 関数を訳し、包みを置く

`RepSlot`、`repSlot`、`repArgSlot`、`iteration`、`suffixes`、`manyMemo`、`skipManyMemo` を、`ExtractRuntimeCore.hs` で訳し、`TranslatedRuntimeCore` に入れる。
`suffixes` の局所の `suffix` と `step` は、`many` の `manyGo` と同じく上位の定義に持ち上げ、`partial_fixpoint` で定義する。
`suffix` の再帰は `evalBody` を通るので、`partial_fixpoint` の単調性に `evalBody` の補題が要る見込みが高い。
その形は骨組みのレビューで示す。
`HsPegRuntime.lean` に、`manyMemo`、`skipManyMemo`、`repSlot`、`repArgSlot` の包み (名前を `List HsChar` で受けるもの) を置き、`runtimeType` と `runtimeFunctions` に行を足す。
生成したパーサが使わない `many1Memo`、`skipMany1Memo`、`newRepTable`、`newRepArgTable` は訳さない。

### 定理

`RuntimeCoreProof` に、`memo_outcome` にならう `suffixes_outcome` を足す。
前提は `memo_outcome` と同じく `Strict`、`StoreOnly`、`w.logs = []` と、エラーの切片が空の項目である。
`manyMemo_off` と `skipManyMemo_off` は、`cfgMemo` が切れていれば `many (iteration name p)` と `skipMany (iteration name p)` に等しいことを述べる。

`invariant1_translated_file_value` などの値の定理は、本体の命題を `HsPegRt.manyMemo (repSlot ∘ peg'rep'File'1) …` の形に述べ直す。
あわせて、`invariant1_translated_many_step` に当たる `manyMemo` の補題を足し、値の定理が述べる値 (取り出した最上位の項目の列) は変えない。

### 厳密なファイルのパーサ

`ExtractSelfHostedFile.hs` は、`PegRt.manyMemo (PegRt.repSlot PegPrelude.. peg'rep'<rule>'<k>) "<name>" (e)` と `skipManyMemo` の形を読み、本体の繰り返しとして抽出する。
`SelfHostedRuntime.lean` の `exec` は、繰り返しを `suffixes` で動かす形に変え、注釈と前提 R7 を、表の欄を含む形に書き直す。
`SelfHostedMemo.lean` は、前提 R7 の表に繰り返しの表を足す。
`invariant1_exec_agrees` など、`exec` の結果を述べる定理の命題は変えない。

### 承認の手順

[ADR 0126](0126-staged-parser-proofs.md) の手順にならい、Lean の骨組み (定義と、証明を `by sorry` で仮置きした定理) と `docs/lean-dependencies.md` を先にレビューに出す。
骨組みでは、`partial_fixpoint` の単調性の扱いと、厳密なファイルのパーサの `exec` の形を示す。
指示者の承認の後に証明を書き、完成時には `sorry` を残さない。

## 実装しないこと

`%nomemo-repeat` で選ばれた繰り返しの速さや、メモ化で計算が減ることは述べない。
`unsafeCoerce` が Haskell で安全であることは、モデルで証明しない。
一つの表を一つの繰り返しだけが使うことは、翻訳器が確かめる (使う呼び出しが一つでなければ止まる)。
構文木を返す形 (`manyMemoS` など) は、自己ホストのパーサが使わないので訳さない。

## 型とデータ構造

```lean
-- RuntimeCore (手で置く語彙)
abbrev RepTable (σ α : Type) := Ref σ (IntMap (Entry α))
abbrev RepArgTable (σ κ α : Type) := Ref σ (IntMap (Map κ (Entry α)))

-- TranslatedRuntimeCore (Internal.hs から訳す)
structure RepSlot (σ α : Type) where
  slotLookup : Nat → ST σ (Option (Entry α))
  slotInsert : Nat → Entry α → ST σ Unit
  slotDelete : Nat → ST σ Unit
```

## 不変条件

- I1: `cfgMemo` が切れているとき、`manyMemo sel name p` は `many (iteration name p)` と同じ結果を返す。`skipManyMemo` も `skipMany (iteration name p)` と同じである。
- I2: `Strict`、`StoreOnly`、`w.logs = []` の下で、スロットがその位置の項目を持たないか、エラーの切片が空で評価と同じ項目を持つとき、`suffixes` は評価した接尾辞と同じ結果、失敗の記録、依存を返す。
- I3: スロットに項目が無い位置で評価すると、`suffixes` はその位置に評価した項目を入れる。
- I4: 翻訳した自己ホストのパーサの値の定理は、本体の形を `manyMemo` に述べ直した命題で成り立ち、述べる値は変わらない。
- I5: 厳密なファイルのパーサの `exec` の結果を述べる定理は、今と同じ命題で成り立つ。
- I6: 翻訳器は、表の欄を使う呼び出しが一つでなければ止まる。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| `cfgMemo` が切れた文脈での `manyMemo` | `many (iteration ...)` と同じ | I1 |
| 空のスロットでの `manyMemo` | 評価して入れ、評価と同じ結果 | I2, I3 |
| 同じ位置の二度目の `manyMemo` | 入れた項目を返し、同じ結果 | I2 |
| 空の一致 (一回目の繰り返しが失敗) | 空の列で成功し、項目を入れる | I2, I3 |
| 繰り返しの中のラベルの送出 | 送出をそのまま返す | I2 |
| 表の欄を二つの繰り返しが使う SelfHosted.hs の変異 | 翻訳器が止まる | I6 |

## 受けいれ条件

- A1: `verification/check-translate-selfhosted.sh` と `verification/check-strict-file.sh` が終了コード 0 で終わる。
- A2: 追加と変更をした定理の公理の閉包に、`sorryAx` と未承認の公理が無い (`Audit.lean`)。

## テスト設計

I1 から I3 は、`RuntimeCoreProof.lean` の定理 `adr0142_i1_memo_off`、`adr0142_i2_suffixes_outcome`、`adr0142_i3_suffixes_stores` をカーネルで検査する。
I4 は、述べ直した `SelfHostedTranslatedProof.lean` の値の定理が通ることで、I5 は `SelfHostedRuntime.lean` の今の定理が通ることで確かめる。
境界の表の行は、小さな文脈と入力で `suffixes` を動かす例の定理 (`adr0142_i2_second_call_replays` など) として置く。
I6 は、`check-translate-selfhosted.sh` の変異に、同じ表の欄を二つの繰り返しが使うように SelfHosted.hs を変えたものを足し、翻訳器が止まる (`untranslated`) ことで確かめる。
A1 と A2 は、実装の後に `verification/check.sh` と、[ADR 0109](0109-run-the-lean-proofs-nightly.md) の夜間の `.github/workflows/nightly-proofs.yml` で確かめる。

## トレードオフ

表の値の型の決め方には、三つの方法がある。
一つは、生成器に `RepTable s a` のように型を書かせる方法である。
ヒント無しで型が決まり `unsafeCoerce` も要らないが、繰り返しの式の型は文法に書かれていないので、生成器が型を推論することになる。
8f0276c は、注釈 (`Internal.hs:986-989`) のとおり、生成器が型を書かずに済むように型を外したので、これを戻すことになる。
二つめは、翻訳器のヒントに欄ごとの型を書く方法である。
27 の欄の型を手で書いて保つことになり、生成したパーサが変わるたびに直す必要がある。
三つめが、翻訳器が型検査の結果から決める方法である。
翻訳器はすでに型検査した木を読んでいるので、追加の入力が要らず、生成器も変えない。
三つめを採る。

翻訳をやめ、自己ホストのパーサの繰り返しをメモ化しない形で生成し直して検査する方法もある。
しかしそれは実際に動くパーサと違うものを検査することになり、[ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md) の目的に合わない。

## 参考文献

- [ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md)
- [ADR 0109](0109-run-the-lean-proofs-nightly.md)
- [ADR 0122](0122-memoise-repetitions.md)
- [ADR 0126](0126-staged-parser-proofs.md)
- [ADR 0129](0129-selectively-disable-repetition-memoisation.md)
