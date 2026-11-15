[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# root-edge

upgrade case: the components of the summands `≥ ε_0` of `v_M(r)` that are lost in `v_M(r) + ψ_w(Y)` are dominated, when `w` is neither `0` nor `v_M(r)` (`RootEdgeWB`)

Status: 🚨 open

## Lemma

At a step of type `t = 2` with `q = P_0(x) ≠ r` (then `x` is the bump child of `q`, and in `M[n]` the copy root `r + L` upgrades to `q`): let `V = v_M(r)` and

`V′ = V + W`, `W = ω^(1 + Σ bump terms of q in M before x) = ψ_w(Y)` (`V′ = qnS M ρ r L q`; it is `v_N(q) = v_N(r + L)`).

Let `u` be a level of a copy frame (as supplied by `T2VRAK`; `u ≤ V`). If `w ≠ 0`, `w ≠ V` and `u ≤ w`: for every summand `s` of `V` that is not a summand of `V′` and not below `ε_0 = ψ_0(Ω_1)`, every component `g` of `s` at `u` satisfies

`g ≤ Ω_{V′}`, or `g ≤ d` for a component `d` of `V′` at `u`.

Lean: `RootEdgeWB`, `KAEdgeB`, `t2VRAK_KAG2P_of_WB3` (`V3ACpVSmall.lean`); `RootEdgeW`, `t2VRAK_KAEdge_of_W` (`V3ACpVEdgeW.lean`); `KAEdge` (`V3ACpVKA.lean`). Namespace `Ytosk.ACpV`. `qnS` (`V3T2SeedQNL.lean`). In the form of the top theorem: `T2AtV3 (fun M ρ => T2VRAK (fun _ _ _ _ _ u => RootEdgeWB M ρ u) M)`.

(`KAEdge V V′ u` has three alternatives: `g ≤ Ω_{V′}`; the last summand of `V′` has the subscript `V`; `s` is below the last summand of `V′` and `g` is below a component of `V′`. Under `w ≠ V` the second is excluded, and `s < W` holds for a lost summand.)

## Tree

No children. This lemma is a leaf.

## Points

- It gives `KAEdge V V′ u` at every copy frame (`rootEdgeW_of_B`, `t2VRAK_KAEdge_of_W`, green), and that gives the first field of `KAG2P` (`../README.md`). It is not proved.
- The values in it are values of `M` under the valuation `ρ` of the step (`M` carries `Inv3V3`); `M[n]` and `M[n − 1]` enter only through the level `u`.
- Proved on the way (all green):
  - at every copy frame `v_P(r) = v_M(r)` (`vP_eq_ctx`, `../root-edge-n2`);
  - `v_N(r + L)` is `v_M(r) + 1` or, for `q ≠ r`, `qnS M ρ r L q` (`vx_shape_ctx`, from `vx_eq`, `vq_eq_gexp`, `qnS_vxs`); for `v_M(r) + 1` nothing is lost (`kAEdge_of_prefix`);
  - `w = 0` (`kAEdge_add_psi0`): a lost summand is `ψ_0(b)` with `b < Y`; its components at the level `0` are `≤ b < Y`, and `Y` is a component of `W` (`comps_below_psi0`, `V3VAncInd.lean`). No bound on `Y` is needed;
  - `w = V` (`kAEdge_add_self`): the second alternative; in `ka_aux` the components of `V` are components of the subscript of `W`;
  - `w < u` (`kAEdge_add_high`): a lost summand is below `ψ_w(Y)` and has no component at `u` (`comps_below_high`, `V3VAncPos.lean`);
  - a lost summand below `ε_0` (`kAEdge_of_B`, `comps_small`): it is `ψ_0(b)` with `b < Ω_1`, and its components are `≤ b < Ω_1 ≤ Ω_{V′}`.
- Measured on `M` alone, at the level `0`, with the first two alternatives only (`KAEdge2`: `g ≤ Ω_{V′}`, or `w = V`; it implies `KAEdge` at every level): `measure_edge_m.py`, results below. The table of the steps by `w`:
  - `w = 0`: lost summands with a nonzero component are rare, and there `g ≤ Ω_{V′}` held;
  - `w = V`: `g ≤ Ω_{V′}` alone fails in 37 steps (all in `graftM36`), so the alternative `w = V` is needed at the level `0`;
  - `0 < w < V`: the class of this residual; in every measured step `g ≤ Ω_{V′}` held;
  - `w > V`: never seen.
- At the levels of the copy frames `g ≤ Ω_{V′}` alone held in every measured instance (`../../v-dom/measure_res_small.log`: 35,265 lost summands with a nonzero component in 30 sets; `../probe_edge.py`). At the level `0` it does not (the 37 steps above).
- What `w` is: `W = ω^X`, `X = 1 + Σ bump terms`; the subscript of `W` is `0`, or the `v` of a child `k` of a bump child of `q` (`bumpX_index`, `V3VAncPos.lean`). Example of `w = V`: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)(4,1,0)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)` (standard): `r = 9`, `q = 10`, `k = 12` has the same row 1 as `r`, the same row-1 parent `0` and the same upgrade target `4`, so `v(12) = v(9)`, and `qnS = Ω_V`.
- Routes for the class `0 < w < V`, not tried: (1) `vAnc_of_vAnc_index` (`V3VAncPos.lean`) reduces the edge to `VAnc r k` (the components of `v(r)` against `Ω_{v(k)}` and the components of `v(k)`); in general `VAnc m j*` can fail where the edge holds (`Ytosk/desc.md`, "VAncJ"). (2) Show `g ≤ Ω_{V′}` directly: `k` is not guarded (`T2GuardVal`, `V3ExpT2W.lean`, gives `v(k) ≤ v(r)` for unguarded `k`), so `W = ψ_{v(k)}(…)` absorbs only the summands of `V` below it.
- The one-step row-1 form at every column (`VAncStep`) is false on grafted standard matrices at an upgrade edge (`Ytosk/desc.md`, "T2VAncStep は偽"). Here the edge is `r → q` with row 2 of `q` equal to 1.
- Earlier forms of this residual in Lean, all implied by it or implying it as stated in the files: `KAEdge` at the copy frames (`V3ACpVKA.lean`), `RootEdgeM` (level `0`, two alternatives) and `RootEdgeMU` (level `u`) on `M` (`V3ACpVEdgeM.lean`).
