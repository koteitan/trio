[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# root-edge

upgrade case, on `M` alone: a component of a summand of `v_M(r)` that is lost in `v_M(r) + ω^(…)` is `≤ Ω` of the sum, or the added summand has the subscript `v_M(r)` (`RootEdgeM`)

Status: 🚨 open

## Lemma

At a step of type `t = 2` with `q = P_0(x) ≠ r` (then `x` is the bump child of `q`, and in `M[n]` the copy root `r + L` upgrades to `q`): let `V = v_M(r)` and

`V′ = V + ω^(1 + Σ bump terms of q in M before x)` (`qnS M ρ r L q`; it is `v_N(q) = v_N(r + L)`).

For every summand `s` of `V` that is not a summand of `V′`, every component `g` of `s` at the level `0` satisfies `g ≤ Ω_{V′}`, or the last summand of `V′` is `ψ_V(y)` for some `y`.

Lean: `RootEdgeM`, `RootEdgeMU`, `KAEdge`, `t2VRAK_KAEdge_of_M`, `t2VRAK_KAEdge_of_MU` (`V3ACpVEdgeM.lean`, `V3ACpVKA.lean`, namespace `Ytosk.ACpV`); `qnS` (`V3T2SeedQNL.lean`). In the form of the top theorem: `T2AtV3 (fun M ρ => RootEdgeM M ρ)`.

A weaker form is enough for the reduction: the same statement at the level `u` of a copy frame instead of the level `0` (`RootEdgeMU M ρ u`; in the form of the top theorem `T2AtV3 (fun M ρ => T2VRAK (fun _ _ _ _ _ u => RootEdgeMU M ρ u) M)`, used by `t2VRAK_KAG2P_of_MU3`).

## Tree

No children. This lemma is a leaf.

## Points

- It gives `KAEdge V V′ u` at every copy frame (`t2VRAK_KAEdge_of_M` with the proved `../root-edge-n2`, green), and that gives the first field of `KAG2P` (`../README.md`). It is not proved.
- It speaks of `M` and of the valuation `ρ` of the step only: no `M[n]`, no `M[n − 1]`, no copy frame, no level. `M` carries `Inv3V3` (`StepCtx3`), so the fields of the invariant are available at exactly the matrix of the statement.
- How the frame form is reduced to it (`t2VRAK_KAEdge_of_M`), for `V = v_P(r) = v_M(r)`:
  - `vx_shape_ctx`, from `vx_eq` (`V3ExpT2X.lean`): `V′ = v_N(r + L)` is `v_M(r) + 1`, or `q ≠ r`, `r + L` upgrades to `q` and `V′ = v_M(r) + last(v_N(q))`.
  - In the first case `V` is an initial part of `V′` (`add_one_eq_app`, `kAEdge_of_prefix`).
  - In the second case `v_N(q) = qnS M ρ r L q` (`vq_eq_gexp`, `V3ExpT2BD.lean`) and `V + last(qnS) = qnS` (`qnS_vxs`).
  - The level `0` gives every level (`comps_sub_z`).
- Each alternative alone was measured in the frame form, and each alone held in every instance:
  - `g ≤ Ω_{V′}` (`../probe_edge.py`, `../probe_edge_cap.log`, 18 sets, 3,000 matrices each): 40,143 pairs (root, level of a copy frame); 6,171 with a lost summand that has a nonzero component. 0 failures.
  - the shape (`../probe_edge2.py`, `../probe_edge2_cap.log`, 16 sets, 2,500 matrices each): in all 1,276 pairs where a lost summand has a nonzero component, the last summand of `V′` has the subscript `V`. In 447 of them a component is above `Ω_V`, and above that last summand.
- The shape alternative says where the content is. `W = ω^(1 + Σ bump terms)` has a subscript: `0`, or the `v` of a child `k` of a bump child of `q` (the head of the largest bump term). In the measured instances that lose a nonzero component this `v(k)` equals `v(r)`; an example is `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)(4,1,0)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)`: `r = 9`, `q = 10`, `k = 12` has the same row 1 as `r`, the same row-1 parent and the same upgrade target, so `v(12) = v(9)`.
- A route that is not tried: split by the subscript `w` of `W`. `w = 0` with `W = ψ_0(X)`, `X < ε_0`: the lost summands are `ψ_0(y′)` with `y′ < X` and their components are `< ε_0 ≤ Ω_{V′}` (terms only). `w = v(k)`: `k` is not guarded or guarded (`T2GuardVal`, `V3ExpT2W.lean`, gives `v(k) ≤ v(r)` for the unguarded ones); show `v(k) = v(r)`, or that nothing with a nonzero component is lost.
- The one-step row-1 form at every column (`VAncStep`) is false on grafted standard matrices at an upgrade edge (`Ytosk/desc.md`, "T2VAncStep は偽"). Here the edge is `r → q` with row 2 of `q` equal to 1; the Lean material for such an edge is `V3VAncInd.lean`, `V3VAncPos.lean` (`vAnc_of_vAnc_index`).
- Measurement of the exact Lean form on `M`: `measure_edge_m.py`; results below.
