[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# drop-keeps-inv

the inputs of the drop lemma hold at the last column of every standard matrix (`HDropInputsV3`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

For every standard `M` (`≠ SRO`, length `≥ 2`) with `Inv3V3 M ρ rk`, the five inputs of the drop lemma hold at the last column `x` (`DropInputsV3 M ρ rk`). Here `ρ′ = drop1 M x rk` is the canonical valuation of `M.take x`, and `o′`, `v′` are its values.

- `hard` (`HardArg`): in a frame of `M.take x` whose last counted child is in the `⊴` relation with the same subscript `s > v(i)`, where the old and the new child both rewrite the state and the high parts differ, the components of the new argument at the level `v(i)` are at most `H s y′`,
- `vst` (`VSmallNew`): the same for a last counted child of `M.take x` whose `v` changes,
- `ws` (`BumpWeakSrcB2`) and `ab` (`BumpAbsCB2`): the strong absorption, or the weak route, at the bump terms,
- `ua`: if `x − 1` upgrades to `k` and `v(k) = v(P_1(x − 1)) + W` with `W ≠ 0`, then every summand `q < W` of `v(P_1(x − 1))` satisfies `q ◁ W`, or the weak condition `WCSP2` holds.

`hDropInputsV3_of_parts` proves `HDropInputsV3` from four residuals, one for each of `hard`, `ws`, `ab`, `ua` (the open children). The four residuals follow from `HDropInputsV3` (`parts_of_hDropInputsV3`): none of them is stronger than the input it replaces. What is proved:

- `vst` is proved (no residual).
- `hard` is reduced to the components in a gap that four term lemmas do not cover; on the samples no instance has such a component (`hard-gap`). A second form of this residual is the bound for the components above the new state at two places of the new state (`HHardTail`, `hDropInputsV3_of_tail`); on the samples no component is above the new state there.
- `ws`: the second part (`WeakCS2`) follows from the drop conclusion and is needed only at two kinds of columns, above `ε_0`; the first part is proved for the weak source `k = x − 1` (`bump-weak-src`).
- `ua`: only the canonical last term is needed, and the cases where the bump term or `v(P_1(x − 1))` is below `ε_0`, or `v(P_1(x − 1))` is a prefix of `v(P_0(x − 1))`, are proved (`upg-abs`).
- `ab` is proved at a column that has `x` as a bump child and whose earlier bump terms do not change, and where the bump term is below `ε_0` (`bump-abs`).

Lean: `HDropInputsV3`, `DropInputsV3`, `dropV3_of_inputs`, `hDropV3_of_inputs` (`V3DropV3.lean`), `hDropInputsV3_of_parts`, `parts_of_hDropInputsV3`, `hDropInputsV3_of_I`, `HDropInputsI`, `drop_all_hardWIB` (`V3ADrDrop.lean`), `hDropInputsV3_of_tail` (`V3ADrTail.lean`), `HardArg` (`V3DropStrong.lean`), `VSmallNew` (`V3DropMain.lean`), `BumpWeakSrcB2` (`WfSdP2.lean`), `BumpAbsCB2` (`WfSdH4.lean`)

## Tree

- ✅ [vst-from-drop](vst-from-drop/README.md) — the input `vst` (`VSmallNew`) follows from the drop conclusion at the child and `VSmallF` of `M`
- 🚨 [hard-gap](hard-gap/README.md) — in a rewriting frame whose child lowers its high part, the components of the new argument above the old child are at most the new state (`HHardGap`)
- 🚨 [bump-weak-src](bump-weak-src/README.md) — there is no deep weak source under a bump child when `x` is a counted child, and a weakly changed `v′` has the weak component condition at a bump-type column and at an upgrade source (`HBumpWeakSrc`)
- 🚨 [bump-abs](bump-abs/README.md) — at a bump term that changes, above `ε_0` and outside the lost leaf bump child, the summands of `v(P_1 i)` are absorbed by `◁`, or the weak route holds (`HBumpAbs`)
- 🚨 [upg-abs](upg-abs/README.md) — at the lost upgrade of `x − 1`, above `ε_0`, the summands of `v(P_1(x − 1))` are absorbed by `◁`, or the weak condition holds (`HUpgAbsC`)

## Points

- The drop lemma itself is proved (`drop_all_hardW2B`): from the inputs it gives `DropV3 M ρ rk`, the relation between the values of `M.take x` and of `M`. What is open is the inputs.
- The conclusion `HDropV3` is used in many places: `prefix_inv`, the context `ctx3`, and the lower bounds of the surjectivity side (`hEngPath_of`, `hCntAtG0_of`).
- Where each input is used (read in `WfDrE1.lean`, `WfSdP2.lean`, 2026-11-15):
  - `hard`: once, in the `o` step `po_of_hard2`, through `node_ot_hard` (`V3DropStrong.lean`). It gives that `o′(i) = ψ_{v(i)}(H s y′)` is standard in the case "both rewrite, same subscript, `v(i) < s`, different high parts".
  - `vst`: in `po_of_hard2` (the components of the subscript of the new last child), and it is passed to the conclusion `DropV3` (used by `drop_presD2` for `VSmallF` of the prefix).
  - `ws`, first part (`BumpWeakShapeSrcB`): in `bump_relB2`, weak case, when `x` is a counted child of `i`: it gives the third alternative of `CntX`.
  - `ws`, second part (`WeakCS2`): in `bump_relB2`, weak case (the component condition of `v′(i)` at a bump-type `i`), and in `pv_of_hardW2` at a column `i` with `i + 1 < x` that upgrades to `k` when `v(k)` changes weakly.
  - `ab`: in `bump_relB2`, strong case (`StrongG`), when the bump term is not below `ε_0`.
  - `ua`: in `pv_of_hardW2` at `i = x − 1` when the upgrade of `x − 1` is lost and the absorption fails.
- Nothing is known about `ρ′` beforehand. The invariant of `M.take x` is derived from the drop lemma (`prefix_inv`). When the inputs are proved, the available facts are `Inv3V3 M ρ rk`, the structure `SInv M`, `Cons (M.take x) ρ′`, `chg_off` (outside `ChgX` the values agree) and `chg_struct`.
- Method that worked (2026-11-15). The drop lemma is an induction on the rank of the calls of `M.take x`. An input is used at one call, where the conclusion (`PO`, `PV2`) at every call of smaller rank is known. So an input can be replaced by its inductive form, with these facts as premises, and an input that follows from them is not an input. `V3ADrDrop.lean` contains copies of the theorems of the induction with this change: `po_of_hardI`, `pv_of_hardWI`, `drop_all_hardWI` (from `po_of_hard2`, `pv_of_hardW2`, `drop_all_hardW2` of `WfDrE1.lean`) and the bump frame `g_levelBI`, `bump_relBI`, `bump_dropBI` (from `g_levelB2`, `bump_relB2`, `bump_dropB2` of `WfSdP2.lean`). After the induction the original fields are recovered from the conclusion (`vsmallNew_of_drop`, `hardArg_of_I`, `weakCS2_of_drop`, `shapeSrcB_of_I`), which gives the exact type `HDropInputsV3`.
- What limits the narrowing. The exact type `DropInputsV3` has to be produced, so a field can be narrowed only if the full field follows from the narrow form and the drop conclusion. This works for `vst`, `hard`, and both parts of `ws` (the weak alternative of `PV2` contains `WCSP2` and `CntX`). It does not work for the parts of `ab` and `ua` that the induction does not use: when `v′(i) ⊴ v(i)` the drop conclusion says nothing about the absorption, and `ab` also covers guards that the induction does not use. Dropping these parts needs a change of the type `DropInputsV3` (the orchestrator's decision): the induction itself needs `ab` only with `σ′ = ρ′`, `i < x`, `StrongG`, and the weak alternative of `ua` only when the absorption fails. A case of `ab` or `ua` that is proved outright can be removed from the residual (done for `ab` at a lost leaf bump child).
- The term lemma `comps_small_of_lhd` (`V3ADrDrop.lean`): if `v′ ◁ v`, `v′` is standard, and every component of `v` at a level `a` is at most `Ω_v` or at most `B`, then every component of `v′` at the level `a` is at most `Ω_{v′}` or at most `B`. The proof is a descent on the size of a bad component, choosing `c` in the definition of `◁` as the head subscript of the bad component. The same descent, with `c` the bad component itself, proves `hard_descent`.
- Measured in the original form, field by field (`probe_inputs.py`; a random sample of at most 3,000 matrices of each of the 79 sets below 100 MB, 195,821 matrices; log `log_inputs_cap3000.txt`): `hard` 348,634 instances, `vst` 500,824, `ws` shape 6,571, `ws` component condition 56,497, `ab` 5,085, `ua` 106,944; 0 failures in every field. The 7 sets above 100 MB, at most 1,500 matrices each (10,500 matrices; log `log_inputs_big_cap1500.txt`): `hard` 22,616 instances, `vst` 15,534, `ws` shape 12, `ws` component condition 1,296, `ab` 965, `ua` 1,232; 0 failures. The four residuals follow from the original inputs in Lean (`parts_of_hDropInputsV3`), so earlier measurements of the original inputs cover them.
- False forms found earlier: the strong absorption at an upgrade (`UpgAbsX`), and the shape `HDropU`, which fails on expanded matrices of the special family `Bad2`. The present inputs use the weakened conditions (`WCS2`, `BumpAbsCB2`).
- Probes in this directory: `probe_inputs.py` (the five inputs in the original form), `probe_ws.py`, `probe_wcu.py` (the residual of `ws` in the present form), `probe_gap3.py`, `probe_gap4.py`, `probe_gap5.py`, `probe_gap6.py`, `probe_gap7.py` (the residual of `hard` in the present form), `probe_small.py`, `probe_uae.py`, `probe_ab.py` (classes of the residuals of `ua`, `ab`), `probe_vst.py`, `probe_hard.py`, `probe_gap.py`, `probe_gap2.py`, `probe_ua.py` (classes of the instances), `probe_oldup.py`, `probe_vsanc.py`, `probe_ancdom.py` (statements about the old values), `bf_hard.py` (brute force of the term form of `hard`), `check_cex2.py`, `check_cex3.py`, `check_cex4.py` (counterexamples of the term form of `hard`), `show_hard.py`, `show_hard2.py`, `show_gap.py`, `show_ua.py` (instances with their terms). `run_bg.sh` starts a background job and writes its pid; `run_big.sh` does the same under the lock for the sets above 100 MB; `fill_ws.py`, `fill_ab.py`, `fill_small.py` write the numbers of the probes into the READMEs of the children. Probe written for an earlier form: `tools/probe_dropres.py`.
- The core of the order side (see `expand-t2-keeps-inv/t2-seed-frames/qr-no-switch`) is also a statement about how the change of the last leaf propagates in a drop.
