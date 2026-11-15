[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# root-edge-n2

at every copy frame `v_P(r) = v_M(r)`, so the root edge at the frames with `v_P(r) ≠ v_M(r)` holds (`KAEdgeOff`)

Status: ✅ proved

## Lemma

At a copy frame and a level `u` (as supplied by `T2VRAK`), with `V = v_P(r)` and `V′ = v_N(r + L)`: if `V ≠ v_M(r)`, then `KAEdge V V′ u`.

It holds because there is no such frame: at every copy frame of `P = M[n − 1]` (a column `i ≥ r` of `P` with a counted child), `v_P(r) = v_M(r)`.

Lean: `t2VRAK_KAEdgeOff`, `vP_eq_ctx`, `vr_take_eq`, `KAEdgeOff` (`V3ACpVEdgeOff.lean`, `V3ACpVEdgeM.lean`, namespace `Ytosk.ACpV`). Green, axioms `propext`, `Classical.choice`, `Quot.sound`. No hypothesis besides the step context `StepCtx3`.

## Tree

No children. This lemma is a leaf.

## Points

- `vP_eq_ctx`: `v_P(r) = v_M(r)` at a copy frame. Three cases:
  - `n ≥ 3`: `vr_N` (`V3ExpT2X.lean`) for `P = M[n − 1]`.
  - `n = 2` and `r + 1 < x`: `vr_take_eq`, the proof of `vr_take_le` with equality. `r + 1` is still a column of `P = M.take x`, so `r` keeps its upgrade.
  - `n = 2` and `r + 1 = x`: `P = M.take x` has length `r + 1`, so no column `i ≥ r` of `P` has a child. There is no copy frame.
- Without the frame, `v_{M.take x}(r) ≠ v_M(r)` does happen: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)(4,1,0)(2,1,0)(3,2,1)` is standard (`bms -s` = 1) with `x = 10`, `r = 9`, `L = 1`; `r` upgrades to column 4 in `M` and is the last column of `M.take x`, so `v_M(r) = ψ_0(Ω_1 + Ω_1)` and `v_{M.take x}(r) = 1` (computed with the evaluator). `vr_take_le` gives only `≤` for this reason.
- `vP_eq_ctx` and `vx_shape_ctx` (`V3ACpVEdgeM.lean`) together are the relation from the matrix in Lean: at every copy frame `V = v_M(r)`, and `V′ = V + 1` or `V′ = qnS M ρ r L q`. They can be used for the other residuals of the copy frames (`../../v-dom`).
