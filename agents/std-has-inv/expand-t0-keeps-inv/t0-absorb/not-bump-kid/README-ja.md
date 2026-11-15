[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# not-bump-kid

悪い列の親は bump の子でない（`NotBumpKidXU`、`notBumpKidXU_struct`）

状態: ✅ 証明済み

## 補題

`M` が構造の不変条件 `RowJ` と `BumpLeaf` を持つ行列とする（`SRO` でない標準形はすべて持つ）。すべての `N`・`ρ`・`σ`、上界 `bnd`、悪い集合 `BdXU M N ρ σ bnd` の列 `i` について: `m = P_0(i)`、`p = P_0(m)` なら、`m` は `p` の bump の子でない。

Lean: `notBumpKidX_struct`, `notBumpKidXU_struct`, `t0NotBumpKid_step` (`V3AT0NotBump.lean`)。`NotBumpKidX` (`WfT2X3.lean`), `NotBumpKidXU`, `BdXU`, `notBumpKidXU_of` (`V3AbsUpgShape.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 証明は未証明の補題も値も使わない: `leanman check` は終了コード 0、`#print axioms notBumpKidXU_struct` は `propext`・`Quot.sound`。
- 証明。`BdX`・`BdU` の種類の悪い列 `i` は bump 型なので、`i` の行 2 は 0 でない。もし親 `m` が `p` の bump の子なら、`m` の行 1 は `p` の行 1 に等しい。`RowJ`（行 2 が 0 でない列の行 1 は親の行 1 以上）から `e1(p) = e1(m) ≤ e1(i)`。`BumpLeaf`（`k` の bump の子の子 `c` で `e1(k) ≤ e1(c)` のものは行 2 が 0）から `i` の行 2 が 0 になる。`BdXU` の 3 つ目の種類（上げの形の列に上げを持つ列）では、主張は `UpgAbsShape` の欄である（`notBumpKidXU_of`）。
- 主張は歩の型にも `N` にも上界にもよらない。`t = 2` の入力（`expand-t2-keeps-inv/t2-below`）の同じ欄 `NotBumpKidXU` も同じ定理で証明される。
- 86 集合すべてで、この欄の事例は `t = 0` で 2 件（`tmp/codex/inv3v3_upg_inputs_audit_20261103.py`）。どちらも成り立つ。
