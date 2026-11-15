[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# root-edge

a summand of `V` that is not a summand of `V′` has its components at `u` below `Ω_{V′}` (`KAEdge`)

Status: 🚨 open

## Lemma

At a copy frame and a level `u` (as supplied by `T2VRAK`), with `V = v_P(r)` and `V′ = v_N(r + L)`: for every summand `q` of `V` that is not a summand of `V′`, every component `g` of `q` at `u` satisfies `g ≤ Ω_{V′}`.

Lean: `KAEdge` (`V3ACpVKA.lean`, namespace `Ytosk.ACpV`). In the form of the top theorem: `T2AtV3 (fun M _ => T2VRAK (fun V V' _ _ _ u => KAEdge V V' u) M)`.

## Tree

No children. This lemma is a leaf.

## Points

- It gives the first field of `KAG2P` (`../README.md`, `ka_of_edge`). It is not proved.
- It does not mention the column `i` or the frame. They enter only through the level `u` (a level of some copy frame, `u ≤ V`).
- It holds trivially when `V` is an initial part of the summands of `V′` (`kAEdge_of_prefix`). By `vx_eq` (`V3ExpT2X.lean`), `V′ = v_M(r) + 1`, or `V′ = add (v_M(r)) (last (v_N(q)))` when `r + L` upgrades to `q = P_0(x) ≠ r`. So for `V = v_M(r)` only the upgrade case is left: the lost summands of `V` are the ones below `W = last(v_N(q))`, and `V′ = v_N(q)`.
- `V = v_M(r)` is proved for `n ≥ 3` (`vr_N`). For `n = 2` only `v_P(r) ≤ v_M(r)` is proved (`vr_take_le`); on the sample equality always held (`../probe_edge.py`, 23,221 roots).
- It is the edge `r → r + L` of the earlier residual `T2VAncUse` (`V3FDCopyRoot.lean`), restricted to the level `u` and with the bound `Ω_{V′}` only. The earlier edge form was measured with 0 failures on the grafted sets (`Ytosk/desc.md`, 2026-10-24).
- Measured on 18 sets, 3,000 matrices each (`../probe_edge.py`, `../probe_edge_cap.log`): 40,143 pairs (root, level); 24,964 without a lost summand, 9,008 where the lost summands have no nonzero component, 6,171 with nonzero components. 0 failures. The weaker alternatives (below a component of `W`, or of `V′`) were never needed.
- Measurement of the exact Lean form: `../../v-dom/measure_res.py`; results below when the run is finished.
