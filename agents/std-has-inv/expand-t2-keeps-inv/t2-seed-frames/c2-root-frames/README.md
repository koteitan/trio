[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-root-frames

case C2: the frames of `r` in every `M[n]` satisfy the seed properties (`SeedFr QPF`, `SeedFr QVF`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

Case C2: `P_0(x) = q ≠ r`, `q` is not the last counted child of `r`, and `upg M (x − 1) = some k`. For every `n ≥ 2` and every valuation `σ` of `M[n]` with `Good3`, each frame of the seed column `r` in `M[n]` satisfies `QPF` (the seed property for `PH3cG` and `FC3`) and `QVF` (the seed property for `VSmallF` and `FrameClosed`).

`hC2r_QPF_of_below_cutB` and `hC2r_QVF_of_below_cutB` prove the two fields `C2r` from `T2BelowAtV3U2` (`../../t2-below`), the sibling hypothesis `HSibColV3` (`../../sibling-v-le`) and one residual, `C2QCutB`, the child below. `hVF21_of_below_cutB` assembles the hypothesis `hVF21` of `translation_order_res30` from them and its two other fields. The other inputs are no longer hypotheses: `C2Kids6` follows from `T2BelowAtV3U2` (`hK6_of_below`; it is also proved with no open lemma in `../../c2-kids`), and the root relation `hC2R4` (`../../c2-root-rel`) follows from `C2QCutB` (`hC2R4_of_cutB`).

Lean: `SeedFr` (`V3PSeedAllG.lean`), `QPF` (`V3SeedPFAll.lean`), `QVF` (`V3SeedVFAll.lean`); fields `SeedPFResV3R19.C2r`, `SeedVFResV3R21.C2r`; `C2QFrame`, `snoc_split`, `m_frames`, `seedFr_QPF_C2`, `seedFr_QVF_C2`, `hC2r_QPF_of`, `hC2r_QVF_of`, `hVF21_of`, `hSh_holds`, `C2QFrameW`, `c2QFrame_of_W`, `hQf_of_W`, `hC2r_QPF_of_q`, `hC2r_QVF_of_q`, `hVF21_of_q`, `hC2r_QPF_of_qW`, `hC2r_QVF_of_qW`, `hVF21_of_qW`, `C2QFrameD`, `c2QFrame_of_D`, `hQf_of_D`, `hC2r_QPF_of_qD`, `hC2r_QVF_of_qD`, `hVF21_of_qD`, `C2QFrameM`, `c2QFrameD_of_M`, `hQf_of_M`, `hC2r_QPF_of_qM`, `hC2r_QVF_of_qM`, `hVF21_of_qM` (`V3AC2Root.lean`, namespace `Ytosk.AC2`); `C2QFrameX`, `c2QFrame_of_X`, `hQf_of_X`, `hC2r_QPF_of_qX`, `hC2r_QVF_of_qX`, `hVF21_of_qX`, `hC2r_QPF_of_below_X`, `hC2r_QVF_of_below_X`, `hVF21_of_below_X` (`V3AC2QX.lean`); `C2QCut`, `c2QFrameX_of_cut`, `hQX_of_cut`, `hC2r_QPF_of_qCut`, `hC2r_QVF_of_qCut`, `hVF21_of_qCut`, `hC2r_QPF_of_below_cut`, `hC2r_QVF_of_below_cut`, `hVF21_of_below_cut` (`V3AC2QCut.lean`); `C2QCutL`, `c2QCut_of_cutL`, `hQCut_of_cutL`, `hC2R4_of_cutL`, `hC2r_QPF_of_below_cutL`, `hC2r_QVF_of_below_cutL`, `hVF21_of_below_cutL` (`V3AC2QCutL.lean`); `C2QCutA`, `qnS_lhdE`, `c2QCutL_of_A`, `hL_of_A`, `hC2R4_of_cutA`, `hC2r_QPF_of_below_cutA`, `hC2r_QVF_of_below_cutA`, `hVF21_of_below_cutA` (`V3AC2QCutA.lean`); `C2QCutB`, `c2_lo_zero`, `c2QCutA_of_B`, `hA_of_B`, `hC2R4_of_cutB`, `hC2r_QPF_of_below_cutB`, `hC2r_QVF_of_below_cutB`, `hVF21_of_below_cutB` (`V3AC2QCutB.lean`); `hC2r_QPF_of_below`, `hC2r_QVF_of_below`, `hVF21_of_below`, `hC2r_QPF_of_below_W`, `hC2r_QVF_of_below_W`, `hVF21_of_below_W`, `hC2r_QPF_of_below_D`, `hC2r_QVF_of_below_D`, `hVF21_of_below_D`, `hVF21_of_below_M` (`V3AC2Kids.lean`)

## Tree

- 🚨 [c2-q-frame](c2-q-frame/README.md) — case C2: the state before `q` in `M[n]` is the state of `r` in `M` with one subterm replaced (`C2QCutB`)

Depends on (not a child): [t2-below](../../t2-below/README.md), [sibling-v-le](../../sibling-v-le/README.md)

## Points

- The frames. `CL N r = CL M r ++ [q]` and `v_N(r) = v_M(r)` (`T2C2Kids`), `CL M r = Lc0 ++ [c0]` with `CL M r ≠ []` (`t2_qn_struct`). So `r` has three kinds of frames in `N`: before `c0` (child in `Lc0`), at `c0`, and at `q`.
- The fields and their users. `QPF = QPHs ∧ QF3s` is read by `seed_frames_PFV3` (`V3SeedPFAll.lean`) for `PH3cG` and `FC3` of `M[n]` (inputs `hSF`, `hSP`). `QVF = QVSF ∧ QFCo` is read by `seed_frames_VFV3` (`V3SeedVFAll.lean`) for `VSmallF` and `FrameClosed` of `M[n]` (input `hN`). `QPHs`, `QF3s` and `QFC` ask something only when the frame rewrites (state `< y` and `Ω_V < ψ_s(y)`); `QVSF` asks at every frame.
- Proved (`seedFr_QPF_C2`, `seedFr_QVF_C2`, green, axioms `propext`, `Classical.choice`, `Quot.sound`):
  - frames before `c0`: the values are those of `M` (`T2C2Kids`), so the properties are the invariant of `M` (`ph`, `fc3`, `vs`, `fc`, `fo`);
  - the frame of `c0`: the state before is that of `M`, and the child goes down by `◁` or stays (`C2LastShape`, proved from `T2BelowAtV3U2` in `c2LastShape_holds`, see `../../c2-root-rel`). `QPHs`, `QF3s`, `QFCo` pass to the lower child by `qT2P_low`, `qT2F_low`, `qFCo_low`; `QVSF` by `vs_changed_bound` when the subscript of `c0` changes (then `c0` is argument-free);
  - the frame of `q`: `QF3s` is vacuous (the state list is not empty), the child is standard by `Good3`. `QPHs`, `QVSF`, `QFC` are the statement `C2QFrame`. It follows from one statement about the two states `X'` (before `q` in `N`) and `X_M` (of `r` in `M`): `X'` is a G3 cut of `X_M` at the level `v_N(q)` (`C2QCut`), with the root relation `T2C2RootRel4` and the seed fact of `T2BelowAtV3U2` (`c2QFrameX_of_cut`, `c2QFrame_of_X`; details in `c2-q-frame`). The value of `q` does not occur in the residual. With the condition that the replaced subscript is `◁`-above `v_N(q)` (`C2QCutL`), the cut gives the root relation too (`lhd_of_cutLN`). The replaced subscript is `v_M(q)`, and `v_N(q)` is equal to, or `◁`, `v_M(q)` (`qnS_lhdE`, proved). The frame of `q` also needs that the low part of `X_M` at `Ω_{v_N(q)+1}` is 0; this follows from `HSibColV3` (`c2_lo_zero`: `c0` and `q` are same-column siblings, so `v_N(q) < v_M(q) ≤ v_M(c0)`). So the only residual is `C2QCutB`: the cut at the subscript `v_M(q)`.
- The earlier residuals `C2QFrameM` and `C2QFrameD` are false: their domination field fails on grafted C2 matrices (smallest: 34 columns; `c2-q-frame`). The entry points with `M` and `D` in the name are kept in the Lean files but have a false hypothesis.
- Measured field by field and frame by frame (`probe_c2r.py`, log `probe_c2r_86sets.log`; the 2,462 C2 matrices of the 86 sets, `n = 2, 3, 4`, 7,386 pairs), 0 failures:
  - before `c0`: 6 frames (only 2 matrices have `Lc0 ≠ []`);
  - at `c0`: `QVSF` 7,386 cases; the frame rewrites in 516 pairs (`QFC` 516 cases); `QPHs` and `QF3s` have no case (when the frame rewrites the state before is 0 and the high part is 0);
  - at `q`: the frame rewrites in all 7,386 pairs with a nonzero state; `QPHs`, `QFC`, `QVSF` 7,386 cases each.
- Measured on the generated C2 matrices (`../../c2-root-rel/probe_c2res.py`, logs `../../c2-root-rel/probe_c2res_gen.log`, `probe_c2res_gen_s13.log`): `C2LastShape` and the three fields of `C2QFrame` have 0 failures on 3,001 further matrices (`n = 2, 3`, 6,002 pairs) and on 1,441 matrices of a third generation (2,882 pairs).
- Measured on grafted C2 matrices (`../../c2-root-rel/graft_c2.py`; 9,471 + 4,885 matrices, `n = 2, 3`, 28,712 pairs; a second generation of 6,528 matrices, 13,056 pairs, with `probe_c2res.py` only, log `probe_c2res_graft_g2.log`), 0 failures: frame by frame with `probe_c2r.py` (logs `probe_c2r_graft_a.log`, `probe_c2r_graft_b.log`), and `C2LastShape`, the fields of `C2QFrame`, `T2C2RootRel4` with `../../c2-root-rel/probe_c2res.py` (logs `probe_c2res_graft_a.log`, `probe_c2res_graft_b.log` there). So the two targets hold on the grafted matrices, where the case qn fails (`../qn-dom-f`).
- The two facts of the open lemma `T2BelowAtV3U2` that the proofs here use, measured directly (`probe_seedfact.py`, log `probe_seedfact.log`; 26,911 C2 matrices, the grafted ones of both generations included, `n = 2, 3`, 53,822 pairs), 0 failures: the seed fact `o_N(r) ◁ o_M(r)` (exact `◁`), and `C2LastShape`. The same on 652 pairs of C2 matrices found among the prefixes of expansions (`probe_seedfact_prefix.log`).
- Related: `../../c2-root-rel` uses the same `C2LastShape` for the state after `c0`.
