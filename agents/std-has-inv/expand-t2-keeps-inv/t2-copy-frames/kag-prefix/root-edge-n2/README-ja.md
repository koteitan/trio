[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# root-edge-n2

すべての写しの枠で `v_P(r) = v_M(r)`。だから `v_P(r) ≠ v_M(r)` の枠での根の辺の主張は成り立つ（`KAEdgeOff`）

状態: ✅ 証明済み

## 補題

写しの枠と段 `u`（`T2VRAK` が与えるもの）で、`V = v_P(r)`、`V′ = v_N(r + L)` とする。`V ≠ v_M(r)` なら `KAEdge V V′ u`。

これが成り立つのは、そういう枠がないからである: `P = M[n − 1]` のどの写しの枠（数える子を持つ `P` の列 `i ≥ r`）でも `v_P(r) = v_M(r)`。

Lean: `t2VRAK_KAEdgeOff`, `vP_eq_ctx`, `vr_take_eq`, `KAEdgeOff` (`V3ACpVEdgeOff.lean`、`V3ACpVEdgeM.lean`、名前空間 `Ytosk.ACpV`)。緑、公理は `propext`・`Classical.choice`・`Quot.sound`。歩の文脈 `StepCtx3` のほかに仮定はない。

## ツリー

子はない。この補題は葉である。

## ポイント

- `vP_eq_ctx`: 写しの枠で `v_P(r) = v_M(r)`。3 つの場合:
  - `n ≥ 3`: `P = M[n − 1]` に `vr_N`（`V3ExpT2X.lean`）。
  - `n = 2` で `r + 1 < x`: `vr_take_eq`。`vr_take_le` の証明を等号にしたもの。`r + 1` は `P = M.take x` の列のままなので、`r` の上げは変わらない。
  - `n = 2` で `r + 1 = x`: `P = M.take x` の長さは `r + 1` なので、`P` の列 `i ≥ r` で子を持つものはない。写しの枠がない。
- 枠がなければ `v_{M.take x}(r) ≠ v_M(r)` は実際に起きる: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)(4,1,0)(2,1,0)(3,2,1)` は標準形（`bms -s` = 1）で、`x = 10`、`r = 9`、`L = 1`。`r` は `M` で列 4 へ上がり、`M.take x` では最後の列なので、`v_M(r) = ψ_0(Ω_1 + Ω_1)`、`v_{M.take x}(r) = 1`（評価器で計算）。`vr_take_le` が `≤` しか言わないのはこのためである。
- `vP_eq_ctx` と `vx_shape_ctx`（`V3ACpVEdgeM.lean`）を合わせたものが、行列から来る関係の Lean での形である: すべての写しの枠で `V = v_M(r)`、かつ `V′ = V + 1` または `V′ = qnS M ρ r L q`。写しの枠のほかの残り（`../../v-dom`）にも使える。
