[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t1-qr-inputs

`t = 1`・`q = r` の局所の入力（`HQRInputsStepV3`）

状態: 🚨 未証明

## 補題

型 `t = 1` で `P_0(x) = r` の歩で、束 `QrInputsStepV3 M ρ r L d0` が成り立つ（`d0 = e0(x) − e0(r)`）:

- `ua`（`UAwRA`）: `x − 1` での吸収。すべての段の成分についての条件
- `loc`（`QrLocStepV3`）: `r` の枠での局所の比較
- `vsf`（`VSFResQ`）: 変わる子での `VSmallF` の残り。新しい値で述べる

Lean: `HQRInputsStepV3`, `QrInputsStepV3`, `QrLocStepV3` (`V3QRStepV3.lean`), `UAwRA` (`WfSdP7.lean`), `VSFResQ` (`WfExQ10.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 86 集合で失敗 0 と測定されている。未証明。
- 欄 `loc` は比較 `DQC` を含む。`t = 1` の下界は、葉の親の枠での上界としてこれを使う（`hEngPath_of`、`V3LBT1.lean`）。
- 今の形では、欄ごとには調べていない。
