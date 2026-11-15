[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-root-rel

case C2: the argument of `o(r)` built from all counted children does not grow (`T2C2RootRel4`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

Case C2, `n ≥ 2`, `σ` a valuation of `N = M[n]` with `Good3`. Let `V = v_M(r)`. Then

`spArg(V, 0, Σ_{c ∈ CL M r} o_N(c))` is equal to, or `◁`, `spArg(V, 0, Σ_{c ∈ CL M r} o_M(c))`.

`hC2R4_of_rwHi` proves the hypothesis `hC2R4` of `translation_order_res30` from `C2Kids6` (`../c2-kids`), `T2BelowAtV3U2` (`../t2-below`) and the residual `C2LastRwHi`, the child below. `C2Kids6` is proved (`hK6_holds`, `../c2-kids`), so what is open is `T2BelowAtV3U2` and `C2LastRwHi`; `hC2R4_of_below_hi` has exactly these two hypotheses.

Lean: `T2C2RootRel4` (`V3CanonBump.lean`), `t2C2RootRel3_of4`; `C2LastShape`, `C2LastRw`, `C2LastV`, `C2At`, `t2C2RootRel4_of`, `t2C2Root_psi_of`, `kids_field2_of_shape`, `frameShape_below`, `bumpInfo_below`, `c2LastShape_of_v`, `c2LastV_holds`, `c2LastShape_holds`, `hSh_holds`, `kids_field2_holds`, `lhdE_step_same_hi`, `C2LastRwHi`, `c2LastRw_of_hi`, `hRw_of_hi`, `C2NoCross`, `argRel_subtree`, `c2LastRwHi_of_noCross`, `hHi_of_noCross`, `hC2R4_of`, `hC2R4_of_rw`, `hC2R4_of_rwHi` (`V3AC2Root.lean`, namespace `Ytosk.AC2`); `hK7_of_below`, `hK6_of_below`, `hC2R4_of_below`, `hC2R4_of_below_hi` (`V3AC2Kids.lean`)

## Tree

- 🚨 [c2-last-rw](c2-last-rw/README.md) — case C2: the state after `c0` when the frame of `c0` at `r` rewrites in `M` and the high part changes (`C2LastRwHi`)

Depends on (not a child): [t2-below](../t2-below/README.md)

## Points

- Notation: `CL M r = Lc0 ++ [c0]` (`CL M r ≠ []` by `t2_qn_struct`), `B` = the state before `c0` (the same in `M` and `N`, by `T2C2Kids`), `o_M(c0) = ψ_s(y)`, `o_N(c0) = ψ_s'(y')`. The two states of the lemma are `step(V, B, s', y')` and `step(V, B, s, y)` (`spArg_snoc`).
- Only the full list `CL M r` is asked. The shorter prefixes lie inside `Lc0`, where `../c2-kids` gives equal values (`t2C2RootRel3_of4`).
- The fields of the statement and their users. There is one field. Its only user is `seedFO_C2_of` (`V3SeedFOC2.lean`, through `T2C2RootRel3`, `T2C2RootRel`), which reads it with `qFO_of_state_lhd` to get that `ψ_V(state)` is standard (`QFO` at the frames of `r` in `N`).
- All Lean results below are green with the axioms `propext`, `Classical.choice`, `Quot.sound`.
- `C2LastShape M ρ r L q`: `o_N(c0)` is equal to, or `◁`, `o_M(c0)`; and if `v_N(c0) ≠ v_M(c0)` then `o_M(c0) = ψ_{v_M(c0)}(0)` and `v_N(c0) ◁ v_M(c0)`. **Proved from `T2BelowAtV3U2` alone** (`c2LastShape_holds`, `hSh_holds`). It is also what the frames of `r` need (`../t2-seed-frames/c2-root-frames`).
  - `C2LastV` (`v_N(c0)` is equal to, or `◁`, `v_M(c0)`; `c2LastV_holds`). `P_1(c0) = r`: `q` is a later sibling of `c0`, siblings do not increase (`SibDec`, `sib_le_lt`), and row 1 of `q` equals row 1 of `x`, which is larger than row 1 of `r`. `v_N(r) = v_M(r)` (`C_root`). If row 2 of `c0` is 0, `c0` upgrades to nothing (a target `c0 + 1` would be a larger sibling, an ancestor target would lie at or before `r`), so `v(c0) = v(r) + 1` in both. If row 2 of `c0` is 1, the engine below `x` gives `BumpInfo M N ρ σ c0` (`t2BelowXS_V3U`, `bumpInfo_below`): the bump terms are the same, or the last child `k` of the last bump child goes down by `◁`; then `v_bump_lhdW` applies (inputs by `g_brel`, as in the case `vbump` of `deps_lhd_otXU`; `lhd_sub_of_psi` is the converse of `lhd_psi_sub`). The absorption `AbsAt` at `c0` comes from the field `AbsWNxU` of `T2BelowAtV3U2`: its two bad shapes are impossible at `c0` (`BadAbsShape` asks `CL N r = Lc ++ [c0]`, but `CL N r` ends with `q`; `UpgAbsShape` asks that the parent does not count `c0`).
  - From `C2LastV` to `C2LastShape` (`c2LastShape_of_v`): `c0` is not a seed column, so the engine gives its frame shape `FrameShapeXU M N ρ σ c0` (`frameShape_below`; `Good3` of the lower expansions from `good3_expand_t2V3`). In the cases with `v_N(c0) = v_M(c0)` the value of `c0` is equal (same children), or `◁` (`o_frame_lhdS` when the last counted child of `c0` goes down; the two bad-parent cases state it). In the remaining case `c0` has no counted child in `M` and in `N`, `o(c0) = ψ_{v(c0)}(0)`, and `lhd_psi_sub` carries `v_N(c0) ◁ v_M(c0)` to the values.
- `C2Kids6` also follows from `T2BelowAtV3U2` (`hK6_of_below`, `V3AC2Kids.lean`): its second field follows from `C2LastShape` (`kids_field2_of_shape`, `kids_field2_holds`: by `lhd_sub_drop` a `◁` that lowers the subscript has argument 0), and its first field is proved in `V3AQSC2KidsF1.lean` (`hK6_of_K7`). Independently, `../c2-kids` proves `C2Kids6` with no open lemma (`hK6_holds`, a chain engine with `≤`); its corollaries `c2_last_oRel`, `c2_last_v` are the `≤` forms of `C2LastShape`, `C2LastV`. The `◁` forms here need `T2BelowAtV3U2`.
- Proved (`t2C2RootRel4_of`): if the frame of `c0` does not rewrite in `M` (not (`B < y` and `Ω_V < ψ_s(y)`)), then it does not rewrite in `N` (field 2 of `T2C2Kids`: `y' ≠ 0` gives `s' = s`, `y' ≤ y`), and `lhdE_step_nn'` turns the relation of the children into the relation of the states.
- The rewriting case is not a consequence of the relation of the children for terms alone. Checked with the exact decision of `◁` (`tools/lhd_exact.py`): for `s = 0`, `y' = Ω_1 + 1`, `y = Ω_1·2`, `ψ_s(y') ◁ ψ_s(y)` holds and `H(s, y') = Ω_1 + ψ_0(Ω_1 + 1)` is not `◁` `H(s, y) = Ω_1·2` (the relation `ψ_0(H(s, y')) ◁ ψ_0(H(s, y))` under a `ψ` holds). The relation under `ψ_V` holds in all cases (`t2C2Root_psi_of`, by `node_lhdD`). So the rewriting case of the relation of the arguments is a separate statement, `C2LastRw`.
- Proved (`lhdE_step_same_hi`, `c2LastRw_of_hi`): `C2LastRw` when the arguments `y'`, `y` of `o_N(c0)`, `o_M(c0)` have the same high part at `Ω_{s+1}`. Only the rewriting pairs with different high parts are left: the residual `C2LastRwHi` (`c2-last-rw`). It follows from the no-crossing condition `C2NoCross` (`c2LastRwHi_of_noCross`, an induction along the subtree of `c0`), which is a sufficient condition and is measured with 0 failures.
- Measured, 0 failures of `T2C2RootRel4`, `C2LastShape`, `C2LastRw`, `C2LastRwHi`, `C2LastV` and of the fields of `T2C2Kids` (`probe_c2res.py`, `probe_c2v.py`, exact `◁`): the 2,462 C2 matrices of the 86 sets with `n = 2, 3, 4` (7,386 pairs; log `probe_c2res_86sets.log`); 3,001 generated C2 matrices with `n = 2, 3` (6,002 pairs; log `probe_c2res_gen.log`): 1,028 from the `../c2-kids` agent and 869 + 1,260 new standard C2 matrices generated here by random surgery on recorded ones (`gen_c2.py`, standardness by yaBMS `bms -s`; `gen_c2_s11.json`, `gen_c2_s12.json`).
- A third generation (`gen_c2_s13.json`, log `gen_c2_s13.log`: 1,441 new standard C2 matrices made by `gen_c2.py` from the first two generations, 19 of them with `Lc0 ≠ []`; `n = 2, 3`, 2,882 pairs; log `probe_c2res_gen_s13.log`): 0 failures of `T2C2RootRel4`, `C2LastShape`, the fields of `T2C2Kids`, `C2LastRw` (734 rewriting pairs) and `C2LastRwHi` (18 pairs).
- Measured structure of `c0` (`probe_c2v.log`, 4,959 C2 matrices, `n = 2, 3`, 9,918 pairs): rows 1 and 2 of `c0` are nonzero, `P_1(c0) = r`, `c0` upgrades to nothing, `c0` has the same column as `q`; `v(c0)` changes in 6,886 pairs, and then exactly one bump term changes (that of the last child of `c0`), through one grandchild (the last one); `AbsAt` at `c0` holds in all pairs. `v_N(i) = v_M(i)` for all `i ≤ r` is false (5,810 pairs): subscripts of proper ancestors of `r` can change.
- Measured structure of the C2 matrices of the 86 sets (`../t2-seed-frames/c2-root-frames/probe_c2trig.log`): `Lc0 = []` in 2,460 of 2,462; only `q − 1` upgrades to `q`; `q − 1` is a child (170) or a grandchild (2,292) of `c0`; `o_N(c0) ≠ o_M(c0)` always; the frame of `c0` rewrites in `M` exactly when it rewrites in `N` (516 pairs yes, 6,870 no). The generated sets add `Lc0` of length 1 to 3 and rewriting frames with a nonzero high part.
