[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-last-dom

case C1: the components of `s′ = qnS` at the levels of `r` in `M` are dominated (`T2VRACDomT`)

Status: 🚨 open

## Lemma

Case C1: `P_0(x) = q ≠ r`, `q` is not the last counted child of `r`, and `upg M (x − 1) = none`. Let `V = v_M(r)`, `s′ = qnS = V + ω^(1 + the bump terms of the children of q before x)`, `τ` a valuation of `M.take x`, and `X₁ = t2X1 M r L τ = spArg(v_τ(r), 0, Σ o_τ(d))` over the counted children `d` of `r` in `M.take x`. For every level `u` of `r` in `M` with `u ≤ V` and every component `g` of `s′` at `u`:

`g ≤ Ω_{s′}`, or `g ≤ X₁`, or `g` is below a component of `V` at `u`.

Lean: `T2VRACDomT`, `t2VRASeedCLast_of_dom` (`V3ACpFSeedCDom.lean`), `qnS`, `t2X1`, `seed_last_CV3` (`V3SeedVF.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Neither `n` nor `M[n]` occurs in the statement. It is the C1 analogue of `T2VRAQNDom` (the case qn, [vra-qn-dom](../../vra-qn-dom/README.md)): the same `s′` and the same levels; the state is `X₁` of `M.take x` instead of the state of `M` before `q`.
- User: `t2VRASeedCLast_of_dom`. In `M[n]`, `o_N(q) = ψ_{s′}(…)` and the state before `q` is `X₁` (`seed_last_CV3`), so the statement is `QVRAt` at the frame of `q`. The level `u = V` alone is `T2SeedCDomR` (`V3CDomR.lean`), where the third alternative is empty.
- Measured with `../probe_seedc.py` (field DomT) on capped samples of the 79 sets below 100 MB (1,317 matrices in C1): 47,942 components at the levels of `r` in `M`, 0 failures.
- At the frames of `q` in `M[n]` with a trigger, every component of `s′` at a level of `r` in `M[n]` is at most the state before `q` (field BL): 95,884 components, 0 failures. So the second alternative alone holds in every measured case. This is not a statement about all components: at the level `0`, which is not a level of `r` in general, 32 of 113,128 components are above the state (field B0).
- Structure of C1 recorded in `Ytosk/redesign.md` (proved in Lean there; not checked again here): `x = bump q`; `q` is the last child of `r` and is not counted in `M` and `M.take x` (an upgrade target that is topped); the siblings from the last counted child `c₀` of `r` to `q` have the same column, and `v(w) > qnS` for each of them before `q` (`decP`, `c_hi_of_decP`, `decPColEq_holds`).
- The frame of `c₀` almost never has a trigger with a nonzero high part (6 pairs (frame, level) of 3,460), so `VSmallRAll` at the frame of `c₀` does not give the bound.
- No proof was attempted.
