[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-last-dom

case C1: the components of `s′ = qnS` at the levels of `r` in `M` are dominated (`T2VRACDomT`)

Status: 🚨 open

## Lemma

Case C1: `P_0(x) = q ≠ r`, `q` is not the last counted child of `r`, and `upg M (x − 1) = none`. Let `V = v_M(r)`, `s′ = qnS = V + ω^(1 + the bump terms of the children of q before x)`, `τ` a valuation of `M.take x`, and `X₁ = t2X1 M r L τ = spArg(v_τ(r), 0, Σ o_τ(d))` over the counted children `d` of `r` in `M.take x`. For every level `u` of `r` in `M` with `u ≤ V` and every component `g` of `s′` at `u`:

`g ≤ Ω_{s′}`, or `g ≤ X₁`, or `g` is below a component of `V` at `u`.

Lean: `T2VRACDomT`, `t2VRASeedCLast_of_dom` (`V3ACpFSeedCDom.lean`), `qnS`, `t2X1`, `seed_last_CV3` (`V3SeedVF.lean`); the second route: `C1Lit`, `C1LevT`, `x1_high`, `x1_closed`, `t2VRASeedCLast_of_lit`, `hSC_res_lit` (`V3ACpFSeedCLit.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- **Why `C1Lit` holds (2026-11-19; `probe_c1src.py`, `probe_c1path.py`, `probe_x1tail.py`; logs `c1src_*.log`, `c1path_*.log`, `x1tail_*.log` for `ext1x_t2`, `expP_t2_C` and the grafted family, all 99,670 matrices of C1 there).** Write `qnS = V + W`, `W = ω^(1 + bump terms of q before x)`, `T = M.take x`. In every case `qnS = v_T(q)`, `P_1(q) = r`, the only column that upgrades to `q` in `T` is `q − 1`, and `v_T(q − 1) = v_T(P_1(q − 1)) + W`. The components of `W` reach `X₁` literally along the row-0 path from `q − 1`, in one of three shapes: (A) `q − 1` is the last child of a bump child `b` of `c₀`, `b` is the last child of `c₀`, `c₀` is topped (78,940 matrices); (B) the same below a later sibling `c′` of `c₀`, which is not counted, and then along the sibling chain of decP (`DecPShape2`: `w′ − 1` upgrades to `w′` and lies under the last bump child of `w`; 20,469); (C) `q − 1` is the last counted child of `c₀`, `c₀` is not topped (261). `X₁` always ends with the summand `o_T(c₀)`: if `c₀` is topped it has no counted child, so its argument is `0` and the frame of `r` at `c₀` does not rewrite; if not, the last counted child `d` of `c₀` has `P_1(d) ≠ c₀` and `v_T(d) ≤ v_T(c₀)`, so the cut of the rewrite drops `o_T(d)` and keeps `o_T(c₀)`. So in the cases A and B `C1Lit` follows from the chain of decP with literal components in place of the inequality, from the shape fact "a topped `c₀` has no counted child in `T`" (`C1TopNoKid`); the case C is left as `C1LitU`.
  - **Proved (codex task 18; checked here; `V3C1Lit.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`)**: `c1Lit_top` (the cases A and B, by the induction of `decP_of_split2` with `DecPShape2` from `decPShape2_of_colEq` and `decPColEq_holds`; the last-child facts from the subtree intervals) and `c1Lit_of : C1TopNoKid M → C1LitU M ρ → C1Lit M ρ`.
  - `C1TopNoKid` measured (`probe_c0kids.py`, `c0kids_*.log`): at every topped `c₀` of the three sets (99,409) every child of `c₀` in `T` is a bump child, `col c₀ = col q`, and the children of `q` before `x` are bump children or there are none.
- Neither `n` nor `M[n]` occurs in the statement. It is the C1 analogue of `T2VRAQNDom` (the case qn, [vra-qn-dom](../../vra-qn-dom/README.md)): the same `s′` and the same levels; the state is `X₁` of `M.take x` instead of the state of `M` before `q`.
- User: `t2VRASeedCLast_of_dom`. In `M[n]`, `o_N(q) = ψ_{s′}(…)` and the state before `q` is `X₁` (`seed_last_CV3`), so the statement is `QVRAt` at the frame of `q`. The level `u = V` alone is `T2SeedCDomR` (`V3CDomR.lean`), where the third alternative is empty.
- Measured with `../probe_seedc.py` (field DomT) on capped samples of the 79 sets below 100 MB (1,317 matrices in C1): 47,942 components at the levels of `r` in `M`, 0 failures.
- At the frames of `q` in `M[n]` with a trigger, every component of `s′` at a level of `r` in `M[n]` is at most the state before `q` (field BL): 95,884 components, 0 failures. So the second alternative alone holds in every measured case. This is not a statement about all components: at the level `0`, which is not a level of `r` in general, 32 of 113,128 components are above the state (field B0).
- Structure of C1 recorded in `Ytosk/redesign.md` (proved in Lean there; not checked again here): `x = bump q`; `q` is the last child of `r` and is not counted in `M` and `M.take x` (an upgrade target that is topped); the siblings from the last counted child `c₀` of `r` to `q` have the same column, and `v(w) > qnS` for each of them before `q` (`decP`, `c_hi_of_decP`, `decPColEq_holds`).
- The frame of `c₀` almost never has a trigger with a nonzero high part (6 pairs (frame, level) of 3,460), so `VSmallRAll` at the frame of `c₀` does not give the bound.
- A second route, with one step proved (`V3ACpFSeedCLit.lean`). Let `T = M.take x`.
  - Proved (`x1_high`, `x1_closed`): every summand of `X₁` is at least `Ω_{V+1}` (from `decP`), `r` is an ancestor of the last column of `T`, so every level `u` of `r` in `T` is `v_T(k)` for a column `k` with `o_T(k) = ψ_u(X₁)` (the lemmas `frame_up`, `path_arg` of agent QN, `V3AQNPath.lean`, repeated in `Ytosk.ACpF`), and the standard form of `o_T(k)` gives: every component of `X₁` at `u` is below `X₁`.
  - Then the frame of `q` in `M[n]` follows (`t2VRASeedCLast_of_lit`, `hSC_res_lit`) from two residuals: `C1Lit` (a component of `s′` at a level `u ≤ V` of `r` in `T` is a component of `V` or of `X₁` at `u`; about `M` and `T` only, no inequality) and `C1LevT` (a path level `u ≤ V` of `r` in `M[n]` is a level of `r` in `T`; the own level `v_N(r) = V = v_T(r)` needs nothing). `T2VRACDomT` and `T2VRAPre` are not used on this route.
  - Measured with `probe_c1.py` on capped samples of the 79 sets below 100 MB (1,500 matrices per set, 3,105 matrices in C1; `c1_small_cap1500.log`): `C1Lit`, 116,092 components, 0 failures; `C1LevT`, 6,210 cases (`n = 2, 3`), 0 failures; every level `u ≤ V` of `r` in `M` is a level of `r` in `T`, 0 failures of 3,105. On the grafted matrices of agent QN (1,093 in C1; `c1_graft3.log`): `C1Lit`, 18,320 components, 0 failures; `C1LevT`, 2,186 cases, 0 failures. On the second generation of these grafts (98 matrices in C1; `c1_gen2.log`): 1,950 components and 196 cases, 0 failures.
  - `C1LevT` goes against the easy direction: the value of `r` in `T` is below its value in `M[n]`, and a frame above `r` rewrites when its state `B` is below the argument passed on (`X₁` in `T`, `σ^{n−1} X₁` in `M[n]`). Measured with `probe_sw.py` (`sw_small_cap1500.log`), at the frames above `r` along its path (4,197 frames in the 3,105 matrices; the path is followed as long as the state is below `σ² X₁`): `B = 0` in 2,681 frames, `0 < B < X₁` in 1,054, `B ≥ σ² X₁` in 441, and `X₁ ≤ B < σ² X₁` in 21. In these 21 the state is below the argument of `M[3]` and not below the argument of `T`; no level `u ≤ V` arises there (`C1LevT` has 0 failures on the same sample).
- Neither `T2VRACDomT` nor `C1Lit`, `C1LevT` was attacked further.
