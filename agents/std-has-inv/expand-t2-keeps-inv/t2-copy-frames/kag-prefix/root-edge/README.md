[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# root-edge

the statement `RootEdgeWC` is not needed (2026-11-19; see kag-prefix)

Status: ✅ proved

## Lemma

At a step of type `t = 2` with `q = P_0(x) ≠ r` (then `x` is the bump child of `q`, and in `M[n]` the copy root `r + L` upgrades to `q`): let `V = v_M(r)` and

`V′ = V + W`, `W = ω^(1 + Σ bump terms of q in M before x) = ψ_w(Y)` (`V′ = qnS M ρ r L q`; it is `v_N(q) = v_N(r + L)`).

Let `u` be a level of a copy frame (as supplied by `T2VRAK`; `u ≤ V`). If `w ≠ 0`, `w ≠ V` and `u < w`: for every summand `s` of `V` that is not a summand of `V′`, not below `ε_0 = ψ_0(Ω_1)` and not a summand of `w`, every component `g` of `s` at `u` satisfies

`g ≤ Ω_{V′}`, or `g ≤ d` for a component `d` of `V′` at `u`.

Lean: `RootEdgeWC`, `KAEdgeC`, `t2VRAK_KAG2P_of_WC3` (`V3ACpVEdgeC.lean`); `RootEdgeWB`, `KAEdgeB` (`V3ACpVSmall.lean`); `RootEdgeW`, `t2VRAK_KAEdge_of_W` (`V3ACpVEdgeW.lean`); `KAEdge` (`V3ACpVKA.lean`). Namespace `Ytosk.ACpV`. `qnS` (`V3T2SeedQNL.lean`). In the form of the top theorem: `T2AtV3 (fun M ρ => T2VRAK (fun _ _ _ _ _ u => RootEdgeWC M ρ u) M)`.

(`KAEdge V V′ u` has three alternatives: `g ≤ Ω_{V′}`; the last summand of `V′` has the subscript `V`; `s` is below the last summand of `V′` and `g` is below a component of `V′`. Under `w ≠ V` the second is excluded, and `s < W` holds for a lost summand.)

## Tree

No children. This lemma is a leaf.

## Points

- **Not needed (2026-11-19, codex task 17; `V3TopKA.lean`; see [kag-prefix](../README.md)).** This statement was used only to give the first field `KA` of `KAG2P` through `KAEdge`, and `KA` is no longer a hypothesis of the top theorems. The statement below and the measurements are kept as a record.
- It gives `KAEdge V V′ u` at every copy frame (`rootEdgeWB_of_C`, `rootEdgeW_of_B`, `t2VRAK_KAEdge_of_W`, green), and that gives the first field of `KAG2P` (`../README.md`). It is not proved.
- The values in it are values of `M` under the valuation `ρ` of the step (`M` carries `Inv3V3`); `M[n]` and `M[n − 1]` enter only through the level `u`.
- Proved on the way (all green):
  - at every copy frame `v_P(r) = v_M(r)` (`vP_eq_ctx`, `../root-edge-n2`);
  - `v_N(r + L)` is `v_M(r) + 1` or, for `q ≠ r`, `qnS M ρ r L q` (`vx_shape_ctx`, from `vx_eq`, `vq_eq_gexp`, `qnS_vxs`); for `v_M(r) + 1` nothing is lost (`kAEdge_of_prefix`);
  - `w = 0` (`kAEdge_add_psi0`): a lost summand is `ψ_0(b)` with `b < Y`; its components at the level `0` are `≤ b < Y`, and `Y` is a component of `W` (`comps_below_psi0`, `V3VAncInd.lean`). No bound on `Y` is needed;
  - `w = V` (`kAEdge_add_self`): the second alternative; in `ka_aux` the components of `V` are components of the subscript of `W`;
  - `w < u` (`kAEdge_add_high`): a lost summand is below `ψ_w(Y)` and has no component at `u` (`comps_below_high`, `V3VAncPos.lean`);
  - `u = w` (`kAEdge_add_same`): a lost summand with a component at `w` is `ψ_w(b)` with `b < Y`; its components at `w` are `b`, those of `b` (below `b` by the standard form) and those of `w`, and `Y` and the components of `w` are components of `W`;
  - a lost summand below `ε_0` (`kAEdge_of_B`, `comps_small`): it is `ψ_0(b)` with `b < Ω_1`, and its components are `≤ b < Ω_1 ≤ Ω_{V′}`;
  - a lost summand that is a summand of `w`, at a level `u ≤ w` (`kAEdgeB_of_C`): its components are components of `w`, hence of `W`. For `w = V` this is every summand of `V`.
- Measured on `M` alone, at the level `0`, with the first two alternatives only (`KAEdge2`: `g ≤ Ω_{V′}`, or `w = V`; it implies `KAEdge` at every level, hence this residual): `measure_edge_m.py`. 79 sets with at most 30,000 matrices each (the whole set if it has at most 60,000; `measure_edge_m_small.log`: 330,902 `t = 2` matrices, 125,268 steps with `q ≠ r`) and the five big sets with 150,000 matrices each (`measure_edge_m_big.log`: 258,219 and 50,334). 0 failures. The steps by `w`:

  | `w` | nothing lost | lost, components `0` only | lost with a nonzero component |
  |---|---|---|---|
  | `w = 0` | 81,780 | 14,656 | 782 |
  | `w = V` | 0 | 2,087 | 69,021 |
  | `0 < w < V` | 6,034 | 94 | 1,148 |
  | `w > V` | 0 | 0 | 0 |

  `g ≤ Ω_{V′}` alone fails at the level `0` in 848 steps, all with `w = V` (smallest: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(4,1,1)(5,1,1)(6,1,0)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)`, `V = ψ_0(Ω_{Ω_{Ω_1}})`, `V′ = Ω_V`). In the other two rows it held in every step.
- Measured at the levels of the copy frames, the exact Lean form (`measure_edge_w.py`, `measure_edge_w_small.log`; 79 sets, 3,000 matrices each, `n = 2, 3`): 20,981 steps with `q ≠ r`, 71,666 pairs (step, level). The premise of this residual (`w ≠ 0`, `w ≠ V`, `u < w`) holds at 2,600 pairs, and at none of them a summand of `V` is lost: `V′ = V + W` keeps all of `V`. The same on the five big sets, 20,000 matrices each (`measure_edge_w_big.log`): 6,845 steps, 19,176 pairs, the premise at 10 pairs, nothing lost. The same on the five sets `graft2`, `graft4`, `graft5`, `graftD`, `graftE` in full (`measure_edge_w_graft5full.log`): 9,762 steps, 34,888 pairs, the premise at 96 pairs, nothing lost. So on the measured matrices the residual holds because it has nothing to bound. The 18 pairs of the class `0 < w < V` that lose a summand all have `u = w`, the proved case (the same log; `measure_edge_w_small_v1.log` is the run before that case was proved).
- A stronger form without components is therefore a candidate: under the same premise no summand of `v_M(r)` is lost (`RootEdgeS`, with `rootEdgeWC_of_S`, `V3ACpVEdgeC.lean`). Without the premise on the level it is false: at the level `0` on `M` alone 1,242 steps of the class lose a summand (the table above). It is measured only as above.
- The lost summands on `M` alone, without the level (`measure_shape.py`, `measure_shape_small.log`): 79 sets, at most 12,000 matrices each (the whole set if it has at most 25,000); 76,514 steps with `q ≠ r`, 41,695 of them with `w ≠ 0`, 38,336 with a lost summand. The lost summands: 7,831 below `ε_0`; 33,054 summands of `w` with `w = V`; 432 summands of `w` with `0 < w < V`; 253 of neither kind, all with `0 < w < V`. So the statement "lost implies below `ε_0` or a summand of `w`" is false without the level. In all 253 cases the components at the level `0` were `≤ Ω_{V′}`; smallest example: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(5,1,0)(4,2,0)(5,3,1)(6,3,1)(7,3,0)(5,3,1)(6,3,1)(7,1,0)(6,3,0)(7,4,1)(8,4,1)(9,3,0)(10,4,1)(11,4,1)(12,2,0)(11,4,1)`, `V = S + Ω_ω` with `S = ψ_ω(ψ_ω(Ω_ω))`, `W = Ω_S`, the lost summand `Ω_ω` is not a summand of `w = S`.
- Why no level `u < w` occurs where a summand is lost is not understood. Measured (`probe_mech.py`, `probe_mech_cap.log`, 23 sets, 4,000 matrices each; the class `w ≠ 0`, `w ≠ V`; `n = 2, 3`): in the 146 pairs (step, `n`) that lose a summand the lowest level of a copy frame is `u = w` or above; in the 480 pairs that lose nothing it is below `w` in 188. A guess that is false: "a lost summand means that `q` is not a counted child of `r`, so `r` has no path level". Among the 73 pairs with `n = 2` that lose a summand, `q` is counted at `r` in 47, and `r` has a path level in 57; for `n = 3`, `q` is always counted at `r`.
- In the class of this residual `k` (the column with `v(k) = w`) is always unguarded with a smaller row 1 than `r` (`probe_w.py`, `probe_w_cap.log`, 379 steps). In the examples printed by `show_w.py` (6 of each kind): a step of the class that loses a summand has `V = S + 1 + 1` or `S + S` and `W = Ω_S`, and its only copy-frame level is `u = V` (the column `r` has no path level); a step with a level `u < w` has `W` below every summand of `V`.
- At the levels of the copy frames `g ≤ Ω_{V′}` alone held in every measured instance (`../../v-dom/measure_res_small.log`: 35,265 lost summands with a nonzero component in 30 sets; `../../v-dom/measure_res_rest.log`, `../../v-dom/measure_res_big2.log`; `../probe_edge.py`), and there every lost summand with a nonzero component had `w = V` (4,560 instances in the last two logs, 1,276 pairs in `../probe_edge2.py`).
- What `w` is: `W = ω^X`, `X = 1 + Σ bump terms`; the subscript of `W` is `0`, or the `v` of a child `k` of a bump child of `q` (`bumpX_index`, `V3VAncPos.lean`). Example of `w = V`: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)(4,1,0)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)` (standard): `r = 9`, `q = 10`, `k = 12` has the same row 1 as `r`, the same row-1 parent `0` and the same upgrade target `4`, so `v(12) = v(9)`, and `qnS = Ω_V`.
- Routes for the class `0 < w < V`, not tried: (1) `vAnc_of_vAnc_index` (`V3VAncPos.lean`) reduces the edge to `VAnc r k` (the components of `v(r)` against `Ω_{v(k)}` and the components of `v(k)`); in general `VAnc m j*` can fail where the edge holds (`Ytosk/desc.md`, "VAncJ"). (2) Show `g ≤ Ω_{V′}` directly: `k` is not guarded (`T2GuardVal`, `V3ExpT2W.lean`, gives `v(k) ≤ v(r)` for unguarded `k`), so `W = ψ_{v(k)}(…)` absorbs only the summands of `V` below it.
- The one-step row-1 form at every column (`VAncStep`) is false on grafted standard matrices at an upgrade edge (`Ytosk/desc.md`, "T2VAncStep は偽"). Here the edge is `r → q` with row 2 of `q` equal to 1.
- Earlier forms of this residual in Lean, all implied by it or implying it as stated in the files: `KAEdge` at the copy frames (`V3ACpVKA.lean`), `RootEdgeM` (level `0`, two alternatives) and `RootEdgeMU` (level `u`) on `M` (`V3ACpVEdgeM.lean`).
