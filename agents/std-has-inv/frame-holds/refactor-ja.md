[← Back](../README.md) | [English](refactor.md) | [Japanese](refactor-ja.md)

# refactor

今の形の `HFrameV3` を最上位の定理から消すための編集

これは計画である。実行しておらず、コンパイルもしていない: 既存のファイルを編集するからである。確かめてあることは下に
挙げる。

## 確かめてあること

- `draft_deps3.lean`（緑。コミット済みの `lakefile.toml` の 844 個の root と `V3AFrMain` を import する）が、`Inv3V3` の
  枠の欄・その構成子・`FrameV3`・`FrameAtN`・`inv3V3_of_parts`・葉の条件に触れる宣言を、ビルド全体から列挙する。出力は
  `deps3.log`。この実行で他の担当が足したファイルは、この一覧に入っていない（`V3AT1QnInn.lean` は `inv3V3_of_parts`
  を呼ぶ）。
  - `Inv3V3.adsx`・`.aus`・`.tp1`・`.tplosx`: 読むのは `V3Main.qn_carrierV3` だけ。
  - `Inv3V3.tp1w`・`.tploq`・`.auw0`・`.trigs`・`.tplon`・`.adn0`: 読む宣言はない。
  - `Inv3V3.mk`: `WfExQ1.Inv3V2A.toV3`・`WfExQ2.inv3V3_of_parts`。`Inv3V3.casesOn`: 使う宣言はない。
  - `inv3V3_of_parts`: `V3Main.expOutV3_of_core`・`V3Main.t2_carrierV3`・`V3Main.t2_carrierV3U`・`V3Main.take_inv`・
    `WfExQ2.expStepQ_V3`・`WfExQ7.expStepQ_V3X`・`WfExQ8.expStepQ_V3Y`・`WfExQ10.expStepQ_V3s`・
    `WfExQ11.expStepQ_V3f`。
  - `FrameAtN`: 上のうち `WfExQ*` にある 5 つと、`WfExQ3.frameAtN_of_glob`・`WfExQ9.expStepQ_V3r`・
    `WfExQ9.qr_chainV3`・`WfExQ10.qr_chainV3s`・`WfExQ11.qr_chainV3f`・`QRStepChain.qr_chainV3f_step`・
    `QRCanonicalChain.qr_chainV3f_tail`・`V3Main.qr_carrierV3`・`V3Main.qr_carrier_stepV3`・
    `V3Main.qr_carrier_tailV3`。
  - `HFrameV3` に触れる宣言は 131 個。ここに名前を挙げたもの以外は、渡すだけである。
- `qn_carrierV3_of_inputsL`（`V3AFrTP1L.lean`、緑）: `StepCtx3 M ρ rk` と `QNFrameInputsL M ρ rk` = `M` の `TP1LeafS`・
  `TPLoSX`・`AbsDSX`・`AbsUS` から、歩 `t = 1`・`q ≠ r` が出る。読むのは `ph` で、不変条件の枠の欄は読まない。
- `draft_refactor_defs.lean`（緑）: `WfExQ2.lean` の import だけで、10 欄を除いた不変条件、枠の引数のない
  `inv3V3_of_parts`、`TP1LeafS`・`QNFrameInputsL`、編集 2 の定義し直した `HFrameV3` が型検査を通る。

## 編集

1. `WfExQ1.lean`: `Inv3V3` から 10 欄 `adsx`・`aus`・`tp1`・`tplosx`・`tp1w`・`tploq`・`auw0`・`trigs`・`tplon`・`adn0` を
   外す。`Inv3V2A.toV3` をそれに合わせて短くする。
2. `WfExQ2.lean`: `inv3V3_of_parts` から引数 `F`・`hTP`・`hTPW` を外す。`FrameV3` と `FrameAtN` は要らなくなる。定義
   `TP1LeafS`・`QNFrameInputsL` をここへ移し（使うのは `CL`・`stB`・`CPairG`・`DepX`・`drop1`・`AbsDSX`・`TPLoSX`・`AbsUS` で、
   どれもこのファイルより前に定義されている）、次のように定義し直す。

   `HFrameV3 : Prop := ∀ M ρ rk, Std M → M ≠ SRO → M ≠ [] → Inv3V3 M ρ rk →`
   `  (∀ j, 1 ≤ j → j < M.length → Inv3V3 (M.take j) (drop1 M j rk) rk) → QNFrameInputsL M ρ rk`

   名前を残せば、`hF` を渡すだけの 131 個の宣言は変えずに済む。最後の列を除く関係 `DropV3` はこれより後
   （`V3TakeV3.lean`）で定義されている。証明がこれを仮定として要するなら、その定義をこのファイルより前へ移す。
3. `inv3V3_of_parts` を呼ぶ宣言（上の一覧）: 行 `obtain ⟨F, hTP, hTPW⟩ := hF …`（または `hFr …`）と 3 つの引数を消す。
   `last_inv`・`expOutV3_of_core`・`t2_carrierV3U` は、呼ぶ側を変えないために、使わない引数 `hF` を残す。
4. 型 `FrameAtN …` の引数を持つ宣言（上の一覧）: その引数と、呼ぶ側の実引数を外す。`WfExQ3.frameAtN_of_glob` は消す。
5. `V3QNCarrierV3.lean`: `qn_carrierV3` に `hF : HFrameV3` を取らせ、4 つの事実を
   `hF M ρ rk C.std C.ne C.nonempty C.I C.pre` から得る。本体は `qn_carrierV3_of_inputsL` のもので、
   `t1_main_vlocSX3L`（`V3AFrTP1S.lean`・`V3AFrTP1L.lean`）を要する。呼ぶ側の `expOut1_of_step_inputs` は `hF` を持つ。
6. `V3AFrSplit.lean`・`V3AFrStep.lean`・`V3AFrMain.lean` は今の `HFrameV3` についてのものである。編集のあとは、
   `lt_fsD_app`・`TP1LeafPfx`・`seedGeE_of_ctx`・`tp1LeafS_of_pfx` を除いて不要になる。

## 編集のあと

`HFrameV3` は帰納法の歩での主張になり、`HQNInputsV3`（`t1-qn-inputs`）と同じ種類になる: `M` とその接頭辞の `Inv3V3` を
持つ行列 `M` での、4 つの事実 `TP1LeafS`・`TPLoSX`・`AbsDSX`・`AbsUS`。部分 `frame-unused` と `frame-leaf`（添字
`ψ_μ(1)` での `TP1LeafG`）は消える。4 つの事実について分かっていることは `frame-qn` と `frame-leaf` にある。
