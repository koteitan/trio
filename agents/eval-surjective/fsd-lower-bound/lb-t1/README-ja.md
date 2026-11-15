[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t1

`t = 1` の下界（`HEngPath`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

`t = 1`、`N = A[n]`、`η = o_N(x)` のとき、`x` への道の上の呼び出し `c` で `fsD(o_A(c), η) ≤ o_N(c)`。

`hEngPath_of` は、`HDropV3`・`HFrameV3`・`HQRInputsStepV3`・すべての標準形の `Inv3V3`・`Desc3`・`HDiagT1` から `HEngPath` を証明している。

Lean: `hEngPath_of`, `oShapeD_of_oShape`, `translation_surj_res37` (`V3LBT1.lean`)

## ツリー

子はない。この補題は葉である。

依存（子ではない）: [std-has-inv](../../../std-has-inv/README-ja.md)

## ポイント

- このディレクトリに作業は残っていない。未証明の仮定は `std-has-inv` の葉で、もともと最上位の定理の仮定である。
- 材料: 写しの関係 `o_{A[n]}(x) = o_{A[n−1]}(r)`（`true_glue_eq`）、形の補題 `hOS_t1`・`dv_shape`、葉の値 `o_A(x) = Ω_{v(r)+1}`（`o_last_t1`）、`not_depX_v_r1`、`hF1_t1`。
- 基は葉 `x` で、等号を与える（`η = o_N(x) ≠ 0`）。
- 葉の親の枠での上界は、親が `r` のとき（`q = r`）、`HQRInputsStepV3` の比較 `DQC` から取る。`n = 2` の葉での上界は、最後の列を除く補題から取る。
