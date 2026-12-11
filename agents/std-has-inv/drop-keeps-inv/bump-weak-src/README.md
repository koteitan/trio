[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-weak-src

there is no deep weak source under a bump child when `x` is a counted child, and a weakly changed `v′` has the weak component condition at a bump-type column and at an upgrade source (`HBumpWeakSrc`)

Status: 🚨 open

## Lemma

Let `M` be standard (`≠ SRO`, length `≥ 2`) with `Inv3V3 M ρ rk`, `x` its last column, `ρ′` the canonical valuation of `M.take x`. Three statements hold.

- Deep shape (`BumpWeakShapeD`). Let `i` have rows 1 and 2 nonzero, `j` a bump child of `i`, `k` a child of `j` with `k + 1 < x` and `o(k) = ψ_w(y)`, `w ≠ 0`. Assume `k` is a weak source (`o′(k) ≠ o(k)`, `v′(k)` is not `⊴ v(k)`), `PV2` holds at `k`, and `k` has no counted child in `M`. If `x` is a counted child of `i`, then the upgrade of `x − 1` fails the absorption (`UpgBad M ρ (x − 1)`) and the matrix has the bad position (`BadPos M`).
- Component condition at a bump-type column (`WeakCSBump`). Let `i < x` have rows 1 and 2 nonzero, with `v(i)` among the calls that can change (`ChgX M x false i`). If `v′(i)` is standard, not below `ε_0` and not `⊴ v(i)`, then `WCSP2 M ρ i (v′(i))`: `CS (v′(i))` or `WCS2 (v(P_0 i)) (v′(i))`.
- Component condition at an upgrade source (`WeakCSUpg`). Let `i + 1 < x`, row 2 of `i` zero, `i` upgrade to `k` (so `v′(i) = v′(k)` and `v(i) = v(k)`). If `PV2` holds at `k`, `v′(k)` is not `⊴ v(k)` and `CS (v′(k))` fails, then `WCSP2 M ρ i (v′(k))`.

`hDropInputsI_of_parts`, `shapeSrcB_of_I` and `weakCS2_of_drop` give the input `ws` (`BumpWeakSrcB2 = BumpWeakShapeSrcB ∧ WeakCS2`) from this.

Lean: `HBumpWeakSrc`, `BumpWeakShapeD`, `BumpWeakShapeI`, `WeakCSBump`, `WeakCSUpg`, `shape_at`, `shapeI_of_D`, `upgBad_of_weak_last`, `shapeSrcB_of_I`, `weakCS2_of_drop`, `cs_of_lt_E0`, `bump_relBI` (`V3ADrDrop.lean`), `BumpWeakSrcB2` (`WfSdP2.lean`), `BumpWeakShapeSrcB` (`V3BumpDropB.lean`), `WeakCS2`, `WCSP2`, `WCS2` (`WfDrE1.lean`), `UpgBad`, `BadPos`, `CntX` (`V3DropMain.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- On the grafted family (2026-11-17; `../probe_wcu2.py` through `agents/std-has-inv/probe_others_graft.py`, `dropleaves_graft.log`): 168 pairs of `WeakCSUpg`, each below a component of `v(P_0 k)` that is a component of `v(P_0 i)` (76 with `v(P_0 k)` a proper prefix of `v(P_0 i)`); no other class. The input `vst`/`ws` of the drop lemma has 0 failures there.
- The original input has two parts. Shape (`BumpWeakShapeSrcB`): a weak source `k` under a bump child `j` of `i` (either `k < x` with `o′(k) ≠ o(k)` and `v′(k)` not `⊴ v(k)`, or `k = x` the only child of `j` with `v′(i)` not `⊴ v(i)`), with `x` a counted child of `i`, implies `UpgBad M ρ (x − 1) ∧ BadPos M`. Component condition (`WeakCS2`): for every `i < x` with `v′(i)` not `⊴ v(i)`, `WCSP2 M ρ i (v′(i))`.
- Where they are used: the shape in `bump_relBI` (weak case of the `v` step at a bump-type `i`, when `x` is a counted child of `i`; it gives the third alternative of `CntX M ρ i`). The component condition in `bump_relBI` (weak case: it is the component `WCSP2 M ρ i (v′(i))` of the conclusion `PV2`), and in `pv_of_hardWI` at an upgrade source.
- Proved for the component condition (`V3ADrDrop.lean`):
  - `cs_of_lt_E0`: a standard term below `ε_0` has `CS`. So at a bump-type column only a `v′(i)` that is not below `ε_0` remains.
  - `weakCS2_of_drop`: `WeakCS2` follows from the drop conclusion, because the weak alternative of `PV2` contains `WCSP2`. So only the two places where the induction uses it remain (`WeakCSBump`, `WeakCSUpg`).
  - At an upgrade source `i` (upgrading to `k`), `WCSP2 M ρ k (v′(k))` is known from `PV2` at `k`; if `CS (v′(k))` holds, the condition at `i` follows. What is left is the case without `CS`: `WCS2` relative to `P_0(i)` in place of `P_0(k)`.
  - The instances of `WeakCS2` at `i = x − 1` with row 2 zero are not needed: there the induction uses `ua` (see `upg-abs`), whose weak alternative is the same condition.
- Proved for the shape (`V3ADrDrop.lean`):
  - `shape_at`: the alternative `k = x` contradicts "`x` is a child of `i`". For `k < x`, `PV2` at `k` (known in the induction) gives `CntX M ρ k`; its second alternative contradicts `col M j = bump M i`, its third alternative is the conclusion. So only a weak source without a counted child remains (`BumpWeakShapeI`).
  - `shapeI_of_D`, `upgBad_of_weak_last`: for `k = x − 1` the conclusion holds. `x` is not a child of `x − 1`, so `v(x − 1)` can change only by losing its upgrade; if the absorption were strong, `v′(x − 1) ⊴ v(x − 1)` (`v_frame_xm1`), so `UpgBad`; and `x − 1` is a child of the bump child `j` of `i`, which is `BadPos`.
- What the deep shape says. `BadPos` means that the parent of `x − 1` is a bump child of a column above `x`. On paper: when `x` is a child of `i` and `k + 1 < x`, the column `x − 1` lies strictly below `k` (a changed child of `j` is its last child in `M.take x`, `chg_only_last`), so its parent is not a child of a column above `x`, and `BadPos` is false. So the deep shape says that the configuration of its premises does not occur. This is not in Lean.
- Measured in the present form (`probe_ws.py`; random samples of at most 3,000 matrices of each set below 100 MB; log `log_ws_cap3000.txt`): see the numbers at the end of this list.
- Classes of the instances of `WeakCSUpg` (`probe_wcu.py`; the 4 sets that contain them, at most 3,000 matrices each; log `log_wcu_cap3000.txt`; 166 instances): in all of them `k = i + 1`, `P_0(k) = P_1(i)`, `P_0(i) ≠ P_0(k)`, and `v(P_0(k)) ≤ v(P_0(i))`. So what is asked is to pass the domination of the components of `v′(k)` from `v(P_1(i))` to the larger `v(P_0(i))`.
- The original input was measured (`probe_inputs.py`; at most 3,000 matrices of each of the 79 sets below 100 MB, 195,821 matrices, 0 failures): shape 6,571 instances, all with `x − 1` upgrading to an ancestor; component condition 56,497 instances, of which 32,494 at `i = x − 1` and 53,134 with `CS`.
- False forms found earlier (comments in `V3BumpDrop.lean`, `V3BumpDropB.lean`): the shape `children M i = [j]`, `k` first child of `j` (false on the expansions of `Bad2` matrices); the component condition with `WCS` (`g < Ω_1` in place of `g ≤ Ω_{v′}`), false on graftE.
- Earlier probes for these parts: `tmp/claude/measure_ws.py`, `tmp/wf/WfReM/hdropB.py`, `tmp/wf/WfDrE/pv2.py`.
- Numbers (79 sets, 195,819 matrices; 0 failures). Shape: 6,571 instances of the original form, all at `k = x − 1`; so the deep shape has 0 instances, and 0 of the instances have a weak source with a counted child. Instances of `WeakCS2` at a bump-type column: 22,934 (`CS` holds in 21,113, only `WCS2` in 1,821; for `WeakCSBump` see the numbers for `ε_0`). `WeakCSUpg`: 166 instances. Instances of `WeakCS2` that are no longer needed: 32,494 at `i = x − 1` with row 2 zero, 903 at an upgrade source with `CS`; other instances of `WeakCS2`: 0.
- Numbers for `ε_0` (`probe_small.py`; 79 sets; log `log_small_cap1000.txt`). Of the instances at a bump-type column, `v′(i) < ε_0` in 2,077 (proved, `CS`). `WeakCSBump` has the other 6,478 instances: `CS` holds in 5,833, only `WCS2` in 645.
- The paper argument above shows only that `BadPos` is false under the premises, so `BumpWeakShapeD` holds only if the premises never meet (2026-12-11, read again, not in Lean). With `chg_only_last` at `i` (row 2 nonzero) and at `j` (row 2 is `1`), `j` is the last child of `i` before `x` and `k` the last child of `j` in `M.take x`, so `k + 1 < x` puts `x − 1` strictly below `k`, inside the subtree of an uncounted child of `k`. A weak change of `v(k)` then has to come from `x − 1` through the subtree of `k` (by the upgrade of `k` or by its bump terms), so ruling it out is a statement about absorption, of the kind of [bump-abs](../bump-abs/README.md) and [upg-abs](../upg-abs/README.md), not a shape fact.
- A general form behind `WeakCSUpg` is false (2026-12-11; `probe_domg.py`, `domg_sets.log`, the first six of the eleven sets). DomG: for a column `i` with row 1 nonzero and `P_1(i) ≠ P_0(i)`, every component of `a = v(P_1 i)` at a level `u ≤ a` is at most a component of `a′ = v(P_0 i)` at the level `u`. It fails at columns with row 2 nonzero (already at 9 columns, `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)`, `i = 7`: `a = ω`, `a′ = Ω_1`, the component `1` of `a` at the level `0`), as the false `HVAncStd`, and also with row 2 zero (1,878 instances on `graft_family`; 37 columns, `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,1,0)(5,2,1)(6,2,1)(7,1,0)(8,2,1)(9,2,1)(10,1,0)(11,2,1)(6,2,0)(5,2,1)(6,2,1)(7,0,0)(8,1,1)(9,1,1)(10,1,0)(8,1,0)(9,2,1)(10,2,1)(11,1,0)(12,2,1)(13,2,1)(6,2,0)(7,3,1)(8,3,1)(9,1,0)(10,2,1)(11,2,1)(12,1,0)(13,2,1)(8,3,0)`, `i = 36`, `P_1(i) = 28`, `P_0(i) = 29`). At the instances of `WeakCSUpg` the needed components are in `v(P_0 i)` (`../probe_wcu2.py` above), so a proof has to use their shape (`k = i + 1`, the weak change of `v(k)`), not only `P_1(i)` and `P_0(i)`.
