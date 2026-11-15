[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# root-edge

a component of a summand of `V` that is lost in `V′` is `≤ Ω_{V′}`, or the last summand of `V′` has the subscript `V` (`KAEdge`)

Status: 🚨 open

## Lemma

At a copy frame and a level `u` (as supplied by `T2VRAK`), with `V = v_P(r)` and `V′ = v_N(r + L)`: for every summand `q` of `V` that is not a summand of `V′`, every component `g` of `q` at `u` satisfies

`g ≤ Ω_{V′}`, or the last summand of `V′` is `ψ_V(y)` for some `y` (`lev (last V′) = V`).

Lean: `KAEdge` (`V3ACpVKA.lean`, namespace `Ytosk.ACpV`). In the form of the top theorem: `T2AtV3 (fun M _ => T2VRAK (fun V V' _ _ _ u => KAEdge V V' u) M)`.

## Tree

No children. This lemma is a leaf.

## Points

- It gives the first field of `KAG2P` (`../README.md`, `ka_of_edge`). It is not proved.
- It does not mention the column `i` or the frame. They enter only through the level `u` (a level of some copy frame, `u ≤ V`).
- It holds trivially when `V` is an initial part of the summands of `V′` (`kAEdge_of_prefix`). By `vx_eq` (`V3ExpT2X.lean`), `V′ = v_M(r) + 1`, or `V′ = add (v_M(r)) (last (v_N(q)))` when `r + L` upgrades to `q = P_0(x) ≠ r`. So for `V = v_M(r)` only the upgrade case is left: the lost summands of `V` are the ones below `W = last(v_N(q))`, and `V′ = v_N(q)`.
- `V = v_M(r)` is proved for `n ≥ 3` (`vr_N`). For `n = 2` only `v_P(r) ≤ v_M(r)` is proved (`vr_take_le`); on the sample equality always held (`../probe_edge.py`, 23,221 roots).
- Each alternative alone was measured, and each alone held in every instance:
  - `g ≤ Ω_{V′}` (`../probe_edge.py`, `../probe_edge_cap.log`, 18 sets, 3,000 matrices each): 40,143 pairs (root, level); 24,964 without a lost summand, 9,008 where the lost summands have no nonzero component, 6,171 with nonzero components. 0 failures.
  - the shape (`../probe_edge2.py`, `../probe_edge2_cap.log`, 16 sets, 2,500 matrices each): in all 1,276 pairs (root, level) where a lost summand has a nonzero component, `lev (last V′) = V`. In 447 of them a component is above `Ω_V`, and above `W`.
- The shape alternative says where the content is: `W = ω^(1 + bump terms of q in N)` has the subscript `V`, so `V′ = W = ψ_V(y)` and all of `V` is lost. A proof could show: in the upgrade case `W` is `ψ_0(X)` with `X < ε_0` (then the lost summands are `ψ_0(y′)` with `y′ < X`, and their components are `< ε_0 ≤ Ω_{V′}`), or `W ≤` every summand of `V` that has a nonzero component at `u`, or `lev W = V`. The subscript of `W` is the `v` of a child of a bump child of `q`. This is not tried.
- It is the edge `r → r + L` of the earlier residual `T2VAncUse` (`V3FDCopyRoot.lean`), restricted to the level `u`. The earlier edge form was measured with 0 failures on the grafted sets (`Ytosk/desc.md`, 2026-10-24).
- Measurement on the 86 sets: see `../README.md`.
