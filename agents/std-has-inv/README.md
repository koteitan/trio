[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# std-has-inv

every standard `M` (`≠ SRO`, `≠ []`) carries the value invariant `Inv3V3`, and `eval(M[n]) < eval(M)`

Status: ❌ false (refuted in Lean)

## Lemma

For every standard `M` with `M ≠ SRO` and `M ≠ []` there are `ρ`, `rk` with `Inv3V3 M ρ rk`. For every real expansion (`n ≥ 2`, last column `≠ (0,0,0)`) there are `σ`, `rkN` with `Inv3V3 (M[n]) σ rkN` and `root (M[n]) σ < root M ρ`.

`inv3V3_res30` proves the first sentence from the 17 order residuals. They are the open leaves of this subtree.

Lean: `inv3V3_all`, `ExpOutV3`, `StepCtx3`, `ctx3` (`V3MainV3.lean`), `Inv3V3` (`WfExQ1.lean`), `inv3V3_res30` (`V3InvRes.lean`)

## Tree

- ✅ [base-has-inv](base-has-inv/README.md) — `SRO[n]` has the invariant
- 🟡 [frame-holds](frame-holds/README.md) — the frame fields of the last column and the leaf conditions hold at every standard matrix (`HFrameV3`)
- 🟡 [drop-keeps-inv](drop-keeps-inv/README.md) — the inputs of the drop lemma hold at the last column of every standard matrix (`HDropInputsV3`)
- 🟡 [expand-t0-keeps-inv](expand-t0-keeps-inv/README.md) — the expansion of type `t = 0` keeps the invariant and lowers the value
- 🟡 [expand-t1-keeps-inv](expand-t1-keeps-inv/README.md) — the expansion of type `t = 1` keeps the invariant and lowers the value
- 🟡 [expand-t2-keeps-inv](expand-t2-keeps-inv/README.md) — the expansion of type `t = 2` keeps the invariant and lowers the value

## Points

- **The first sentence of the lemma is false** (2026-11-16, agent QN of the workflow of 2026-11-15; checked again by the orchestrator). `Ytosk.AQN.Cex.not_inv3V3` (`V3AQNCex.lean`): the standard matrix `N` =
  `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,1,0)(5,2,1)(6,2,0)(7,3,0)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(5,1,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,0)(11,3,0)(6,2,1)(3,2,0)(4,3,1)(5,3,1)(6,1,0)(7,2,1)(8,2,0)(9,3,0)(4,3,1)`
  (33 columns; `Std N` by 152 expansions from SRO, computed by `decide`; yaBMS: standard, below SRO) has no valuation with `Inv3V3`. The fields that fail are `vra` (`VSmallRAll`, `not_vsmallRAll`) and `fc` (`FrameClosed`, `V3AQNCexFC.lean`), at the frame `(4, 11)` and the path level `0`.
  - Consequence: the 17 order residuals are jointly inconsistent (`Ytosk.AQN.Cex.res30_hyps_false`). The top theorems `translation_order_res30` and `translation_surj_res39` have hypotheses that cannot all hold. Every 🟡 in the tree that depends on this lemma is an implication from a false statement until `Inv3V3` is repaired.
  - `N` is a prefix of `M[2]` for a standard 26-column `M` of the case qn. The shape is a graft: a `t = 1` expansion whose bad root lies above `r` puts a copy of `r` with its children under a bump child of `q`. The 86 sets do not contain such shapes. Test set of grafted matrices: `expand-t2-keeps-inv/t2-seed-frames/qn-dom-f/graft3_matrices.txt` (4,793 standard matrices).
  - Candidates for the repair, measured by agent QN (0 violations on more than 32,000 expansions of grafted matrices; not proved): the weak form of `VSmallRAll` with `g ≤ pre + Ω_s` in place of `g ≤ pre` (`QVRAtW`, `V3AQNWeak.lean`), and `FrameDom` with `C` restricted to `pre + Ω_s ≤ C ≤ X`. The users of the bound (`relR_frameU` in `V3RelRU.lean`, the shadow lemma in `V3ShadowL.lean`) have not been checked against the weak form.
  - Readers of the two fields (2026-11-16, `draft_deps_vra.lean`, output `deps_vra.log`; every declaration of the build, 997 roots): the projection `vra` is used in the value of 30 declarations and `fc` in 35; `VSmallRAll` occurs in the type of 78 declarations, `FrameClosed` in 299, `QVRAt` in 19, `FrameDom` in 30. Among the readers of `fc` are `V3Main.coreW` and `coreC`; `AQS.hK6_holds` (the proof of `c2-kids`) goes through `coreW`, so it has to be checked again after the repair.
  - Repair of `vra`, first stage (2026-11-16, branch `inv-repair`, worktree `tmp/inv/wt`): the second alternative `g ≤ B` of the whole family (`VSmallRAll`, `VSmallRA`, `VSmallRS`, `VSmallRP`, `QVRAt`) is weakened to `g ≤ app B Ω_s`. The users read that alternative only to get `g` below the new state, and `V3InvWTerm.lean` (green, on main) gives this from the weak form: `app B Ω_s < add B ψ_s(y)` for `y ≠ 0` and `app B Ω_s < H s y` for `B < y`. A build of the top modules with the weak definitions stopped first at `V3T0DepU.lean` (two places, both of this kind); the proofs are being repaired there.
  - Repair of `fc`: less direct. `prel_tn_dom` (`V3NodeLhd.lean`) uses `FrameDom a B s (H s y)` at every `C` with `B + c′ < C ≤ H s y`, where `c′ = ψ_{s′}(y′)` is the new child. The weak form (only `C ≥ B + Ω_s`) leaves the range `B + c′ < C < B + Ω_s` when `s′ < s`; there the code dominates a component `w` of `s` (obtained from `c′ ◁ ψ_s(y)` at `Ω_s`) in `C`. The component `B + Ω_ω` of the counterexample is of this kind. The range does occur at drops, and the needed domination holds there: `probe_fd_gap.py` (`fd_gap.log`; the same 334,941 drops) finds 70,579 frames where the old child rewrites and the new one does not, 21,605 of them with `s′ < s`; `FrameDom` on `(B + c′, H s y]` and the weak `FrameDom` (`C ≥ B + Ω_s`) hold at all of them. The range needs no `FrameDom` (on paper, not yet in Lean): `lt` is lexicographic and `app (psi a b c) x = psi a b (app c x)`, so `app B c′ < C ≤ app B Ω_s` gives `C = app B γ` with `c′ < γ ≤ Ω_s` (induction on `B`); then the components of `B` are components of `C`, and the components of `c′` are dominated in `comps u γ ⊆ comps u C` by `c′ ◁ ψ_s(y)` at `γ ≤ Ω_s ≤ ψ_s(y)`. So `fc` can take the weak form, with this argument for the range below `B + Ω_s`. In Lean (main): `InvW.app_between` (`V3InvWTerm2.lean`) and `prel_tn_domW` (`V3InvWNode.lean`): `prel_tn_dom` with `FrameDomW` (`FrameDom` only at `C ≥ app B Ω_s`) in place of `FrameDom`, green. Next: in the worktree, let `FrameClosed` use `FrameDomW` (define it in `V3NodeLhd.lean` after `FrameDom`, and drop `V3InvWNode.lean` there), change the other users (`node_lhdD`, `drop_child_lhdD`, `lhdE_frame_leaf`, `s1_core`) in the way of `prel_tn_domW`, and give the producers `FrameDom.toW`.
  - The conclusion `PO` of the drop lemma holds on the grafted matrices (`probe_po_graft.py`, `po_graft.log`): at every drop of the last column of the 4,793 matrices of `graft3_matrices.txt`, of their `M[2]`, `M[3]` and of every prefix of `M[2]` (334,941 drops, 13,334,743 columns), `PO` (with its weak alternative, decided exactly) and `v_T(i) ≤ v_P(i)` hold. So what is false is the invariant that is carried, not the drop relation.
  - The field `vs` (`VSmallF`) is not broken: in its present (strong) form it holds at all 334,941 matrices of the grafted family (`probe_vsf_graft.py`, `vsf_graft.log`; 9,249,503 components). At the own level `u = v(k)` the third alternative of the `VSmallRAll` family is empty and the bound is the case of `VSmallF`, so the weakening is only needed below the own level: the second alternative becomes `g ≤ B ∨ (u ≠ a ∧ g ≤ app B Ω_s)`.
  - Agent Sib restated the sibling comparison without `Inv3V3`: `ASib.KW.hSibColV3_of_good_mono : HGood → HVMono → HSibColV3` (`V3ASibGood.lean`), and for an arbitrary invariant `ASib.KW.hSibColV3_of_inv` (`V3ASibKW2.lean`). These do not depend on the failing fields.
- The proof is an induction on `Std.exp` (`inv3V3_all`). Its inputs are `HDropV3`, `HFrameV3` and `ExpOutV3 t` for `t = 0, 1, 2`; the children of this directory are these inputs and the base case.
- `M[0]`, `M[1]` and the case of a last column `(0,0,0)` are prefixes of `M`; they are handled by `prefix_inv` (from the drop lemma and the frame lemma).
- The step input is `StepCtx3 M ρ rk`: `M` standard with `Inv3V3`, and the canonical drop valuations of its prefixes. The step output is `ExpOutV3 t`.
- Fields of `Inv3V3`: `cons`, `good` (`Good3`: the values are in standard form and the `o` of counted siblings decrease), `rank`, `vs` (`VSmallF`), `fc` (`FrameClosed`), `fo` (`FrameOT`), `kd`, `td`, `ph` (`PH3cG`), `fc3`, `vra` (`VSmallRAll`), `adsx`, `aus`, `tp1`, `tplosx`, `tp1w`.
- An invariant on the structure of the matrix alone does not give `Good3`: there are non-standard matrices where it fails. The value invariant has to be carried through the induction.
- The earlier bundles `Inv3V` and `Inv3V2` contained false fields. Before adding or changing a field, measure it on all sets, including the extension sets (one more column, grafted shapes, the `t = 2` extensions of the expanded sets). Several fields were true on the basic sets and false there.
- Measurement sets: `tmp/codex/inv3v3_inputs_sets_20261101.json` lists 86 sets (about 19.7 million standard matrices below SRO). The `.pkl` files are not in git.
- Each of the 17 residuals, or an earlier stronger form of it, was measured on these sets with 0 failures. Two of them are false at grafted standard matrices outside the sets in their bare form (`vra-qn-dom`, `qn-dom-f`; see their READMEs). `c2-kids` is proved in Lean; the others are reduced or open (see the tree).
