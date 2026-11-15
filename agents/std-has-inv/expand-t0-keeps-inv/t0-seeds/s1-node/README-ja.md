[← Back](../README-ja.md) | [English](README.md) | [Japanese](README-ja.md)

# s1-node

S1: `r` が `g` の数える子のとき、`o(g)` は節として `RClaimU` つきで下がる（`t0_S1_step`）

状態: ✅ 証明済み

## 補題

型 `t = 0` の歩（`StepCtx3 M ρ rk`）で、`n ≥ 2`、`N = M[n]` の付値 `σ`、`g = P_0(r)`、`r` が `g` の数える子のとき: `X`・`X′` があって、`o_M(g) = ψ_{v(g)}(X)`、`o_N(g) = ψ_{v(g)}(X′)`、`ψ_{v(g)}(X′)` は標準形、`ψ_{v(g)}(X′) ◁ ψ_{v(g)}(X)`、すべての `U` で `RClaimU U ρ σ g`。

Lean: `t0_S1_step`, `t0_S1_core`, `t0NCtx2`, `weak_seed2`, `t0_S1AW_node2`, `s1_core_weakG2`, `weak_seed_hiG2`, `t0_S1AW_nodeHi2`, `comp_lt_psi` (`V3AT0S1.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 証明は未証明の補題を使わない: 落とす補題の結論 `DropV3`（`PO`・`PV2`）と `M.take x` の `Inv3V3` は `StepCtx3` の欄。`leanman check` は終了コード 0、`#print axioms t0_S1_step` は `propext`・`Classical.choice`・`Quot.sound`。
- 列 `r` で `po_lhd_or_weak2`（`WfDrL2.lean`）により 3 つの場合に分ける:
  - `r` での落としが強い（`o_T(r) ◁ o_M(r)`）: `t0_S1N_of`（`V3T0DepS.lean`）
  - `o_T(r)` が弱い葉 `ψ_{w′}(0)` で `v(r) ≤ v(g)`: `t0_S1AW_node2`。最初の写しの根は `N` で `g` の数える子になる。`r − 1` から `r` への上げがあれば `v(g) < v(r)` になるから（`v_par0_lt_of_upg_prev`・`counted_first0G`）
  - 弱い葉で `v(r) > v(g)`: `t0_S1AW_nodeHi2`。数える中間の写しは何個でもよく、0 個でもよい
- 旧い証明 `t0_S1N_cnt`（`V3T0BadNode.lean`）は落とす補題の結論を `PV` で受けていて、成分の条件は `WCS`（`g < Ω_1`）だった。今の結論は `PV2` で `WCS2`（`g ≤ ψ_{w′}(0)`）。補題を `WCS2` で写した。`g < Ω_1` を使っていた所で要るのは `X′ = B′ + ψ_{w′}(0)` に対する `g < X′` だけ。`w′` の成分 `g` は `ψ_{w′}(0)` より大きさが小さいので、`g ≤ ψ_{w′}(0)` から `g < ψ_{w′}(0) ≤ X′` が出る（`comp_lt_psi`）。
- `N` の任意の付値の文脈（`T0NCtx`: 写しの上の値、`o_T(r) < o_M(r)`、`o_T(r) ≤ omid`）は `T0DropF2` から `t0NCtx2` で作る（`V3T0BadSeed.lean` の `t0NCtx_of` の写し）。`N` の `Good3` は使わない。
- ファイルは `../gen/gen_s1.py` が `V3T0ArgB.lean`・`V3T0BadNode.lean`・`V3T0BadSeed.lean` の行範囲から生成する。これらのファイルが変わったら、範囲を確かめて生成し直す。
- 測定した類は親を見よ（`../probes/cls_cap6000.log`）: 強い 21,858 件、弱くて `v(r) ≤ v(g)` 222 件、弱くて `v(r) > v(g)` 956 件。
