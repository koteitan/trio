[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t0-absorb

`t = 0` の吸収の入力（`T0AbsWU`）

状態: ⬜ 未証明

## 補題

型 `t = 0` の歩で、`n ≥ 2` と `N = M[n]` の付値 `σ` について:

- `AbsWNxU M N r ρ σ`: 直した吸収の入力。吸収が成り立つか、行列が悪い形か、上げの形である
- `NotBumpKidXU M N r ρ σ`: 悪い列の親は bump の子でない

Lean: `T0AbsWU` (`V3T0AbsUpg.lean`), `AbsWNxU`, `NotBumpKidXU` (`V3AbsUpgShape.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 強い形は標準形で偽である: 強い吸収 `BumpAbsLo`、上げでの強い吸収 `T0UpgAbsV2`（生成した集合 `std_a`・`std_b` で失敗。偽になる形は `r = x − 1`）。今の形は「悪い形」「上げの形」の選択肢を持つ。
- 86 集合で失敗 0 と測定されている。未証明。
- 同じ組 `AbsWNxU`・`NotBumpKidXU` が `t = 2` にも出る（`expand-t2-keeps-inv/t2-below`）。
