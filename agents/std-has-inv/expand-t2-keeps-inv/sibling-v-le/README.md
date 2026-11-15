[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# sibling-v-le

for adjacent same-column siblings `u < w`, `v(w) ≤ v(u)` (`HSibColV3`)

Status: 🚨 open

## Lemma

For every standard `N ≠ SRO` with valuation `τ` (`Cons`, `Rk`, `Good3`): let `u < w` be children of `p` with no child of `p` between them, `col u = col w ≠ bump N p`, not both counted children of `p`, and suppose `w` has a bump child that has a child. Then `v(w) ≤ v(u)`.

The open part is `HSibColV4`: the same statement with one more hypothesis, "not (`w − 1` upgrades to `w` and `u` is topped)". It consists of exactly two cases (`hSibColV3_iff_R : HSibColV3 ↔ HSibR1 ∧ HSibR2`):

- R1 (`HSibR1`): `u` is upgraded from `u − 1` and topped, `w − 1` does not upgrade to `w`, `w` is counted.
- R2 (`HSibR2`): `w − 1` upgrades to `w`, `w` is topped, `u` is not topped.

Lean: `HSibColV3`, `SibColU3`, `sibColU_of_3` (`V3SibColLeaf.lean`), `decPSibM_of_sibCol` (`V3SibMerge.lean`); `v_lt_of_upg_under_bump`, `upg_leaf_under_bump`, `HSibColV4`, `hSibColV3_of_4` (`V3ASibInfl.lean`); `HSibR1`, `HSibR2`, `hSibColV3_of_R`, `hSibColV3_iff_R` (`V3ASibSplit.lean`); `sibColW_take_x`, `sibColW_prefix`, `inv3V3_sib_all`, `hSibColV3_of_joint` (`V3ASibCarry.lean`); `loc_or_infl_drop`, `loc_or_infl_prefix`, `sib_before_copies`, `StepMonoV3`, `SibCopyU4`, `sibStepV3_of_U4` (`V3ASibStep.lean`); `sibBase_holds`, `hSibColV3_of_mono_copyU4'` (`V3ASibBase.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- This is one of the unsolved cores of the order side. Type: "monotonicity at the last leaf" (a generalization of the drop lemma `drop_all_H`).
- The statement is over all standard matrices. It is used at a step of type `t = 2`, at the step matrix `M` and at `M.take x` (`x` the last column). R1 is the case that `CanonHard3` reads (seeds qn and C). R2 is the first pair `(c0, next)` of the chain in `decPSibM_of_sibCol` when `c0` is not topped; the later members of that chain are not counted in `M.take x`, so by `UAT` they are upgraded from the previous column and topped, and the later pairs are inflation pairs (next point; this reading of the hypotheses of `DecPSibM` is not checked in Lean).
- **Proved (2026-11-15): the inflation case**, `w − 1` upgrades to `w` and `u` is topped. Then `z = w − 1` is a leaf child of the last child `j` of `u`, and `j` is a bump child (`BumpLeaf`; `upg_leaf_under_bump`). `v(z) = v(w)` (`v_upg_eq`), and `v(w) = v(z) < o(z) ≤ Σ o(children of j) ≤ ω^(…) ≤ E(u) ≤ ω^(E(u)) ≤ v(u)`, where `E(u)` is the exponent `1 + Σ bump terms` of `v(u)` (`v_lt_of_upg_under_bump`). The inequality is strict and needs no comparison of the two subtrees. `hSibColV3_of_4 : HSibColV4 → HSibColV3`.
- Proved earlier: the cases where `w` has no bump child, or every bump child of `w` is a leaf (from `S1_std` and a comparison with `natT`).
- Counts (`probes/classes.py`, the 79 sets other than the 7 large ones, at most 6,000 matrices of each; `probes/classes_cap6000.log`): 577,129 instances of `SibColU3`; 572,949 (99.28%) are in the inflation case; 4,180 remain: R1 447, R2 3,733 (3,520 of them in the set `graftU`). No violation. The general statement "same-column siblings do not increase in `v` and `o`" was measured before on all 86 sets with 0 exceptions (`tmp/claude/measure_sibv.py`); `HSibColV4`, `HSibR1`, `HSibR2` are special cases of it.
- Small instances (`probes/check_examples.py`: standard by `bms -s`, class and values by the evaluator). Inflation: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)`, `(p,u,w) = (0,1,4)`, the smallest instance of `SibColU3` in `std_a`, `d3s`, `Cprime`. R1: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(1,1,1)(2,1,1)(3,0,0)`, `(0,4,7)`, with `v(w) = v(u) = ω^ω`. R2: `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(2,1,0)(1,1,1)(2,1,1)(3,0,0)`, `(0,1,5)`, with `v(w) = v(u) = ω^ω`.
- Structure of the residual (`probes/resid4.py`, `probes/resid4_cap6000.log`, the same 79 sets). In R1: `P_1(u) = P_1(w) = p`, `e2(p) = 0`, `e1(u) = e1(p) + 1` (447 of 447; in R2 the same follows from `upg_spec` at `w − 1`, not measured). `E(u)` and `E(w)` are read from the bump parts `BP(u)`, `BP(w)` (the subtrees of the bump children); the children of the bump children have row 1 at most `e1(p)`, except a possible last leaf (`BumpLeaf`). In R1, `u` has only bump children. As lists of columns: `BP(w) = BP(u)` in 342 of the 4,180 (then `E(w) = E(u)` in 323 and `E(w) < E(u)` in 19); `BP(w)` is a proper prefix of `BP(u)` in 801; they differ at a position with a smaller column on the side of `w` in 3,037 (73%). `BP(w)` is never larger.
- False or insufficient forms found here.
  - `E(w) < E(u)` (strict) is false in R1 and R2: equality occurs (323 instances; the R1 and R2 examples above).
  - "On a common prefix of `BP(u)` and `BP(w)` the values at corresponding positions are equal" is false: 98 of the 101 R1 instances where `BP(w)` is a proper prefix (smallest: length 19, `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(4,1,1)(5,1,0)(6,2,1)(7,1,0)(8,2,1)(6,2,0)(1,1,1)(2,1,1)(3,0,0)`, `(0,4,16)`). The values on the path to the end of the shorter part differ.
  - A lemma "equal blocks of columns in the same context have equal values" would cover at most the 342 instances with `BP(w) = BP(u)` (8%), and with the drop lemma the 801 prefix instances (27% together). The other 73% need a comparison of different subtrees, which is order preservation itself, relative to a context.
- **Route: carry the sibling comparison through the induction on `Std.exp`**, as `SibColW M ρ` beside `Inv3V3 M ρ rk`. What is proved in Lean (2026-11-15):
  - The base case `SRO[n]`: every pair is an inflation pair (`sibBase_holds`).
  - Prefixes (`n ≤ 1`, last column `(0,0,0)`): `sibColW_take_x`, `sibColW_prefix`. For a pair `(u, w)` of `M.take x`: `v′(w) ≤ v(w)` (drop lemma), `v(w) ≤ v(u)` (`SibColW M`), and `v′(u) = v(u)` unless the call `(v, u)` is in the changed set `ChgX`; in that case `chg_struct` gives "`w − 1` upgrades to `w` and `u` is topped", the inflation case in `M.take x`.
  - Expansion `N = M[n]`, `n ≥ 2`, pairs with `w < x`: `sib_before_copies`. The pair is a pair of `M`. `v_N(u) = v_M(u)` or the pair is an inflation pair of `N` (`loc_or_infl_prefix` along the prefixes of `N` down to `N.take x = M.take x`, `loc_or_infl_drop` from `M`). So only `v_N(w) ≤ v_M(w)` is needed: `StepMonoV3` (for every `i < x`, `v_N(i) ≤ v_M(i)`).
  - The induction with the joint invariant: `inv3V3_sib_all`, `hSibColV3_of_joint`, `hSibColV3_of_mono_copyU4'`. `HSibColV3` follows from `HDropV3`, `HFrameV3`, `StepMonoV3`, `SibCopyU4` (the pairs of `M[n]` with `x ≤ w`, outside the proved cases) and `ExpOutV3S t` for `t = 0, 1, 2`.
  - `ExpOutV3S t` is the engine output `ExpOutV3 t` with the sibling comparison of `M` and of its proper prefixes as a local input. The present proofs of `ExpOutV3 2` take the global `HSibColV3`, but use it only at the step matrix `M` and at `M.take x` (`seedVFResV3R2_of`, `seedVFResV3R20_of`). Until `ExpOutV3 2` is restated in the local form, the route is circular as a proof of `HSibColV3` from the other residuals.
- Why the earlier failed route (3) is repaired. "Pairs before the copies change their values": a change of `v(u)` forces the inflation case; a change of `v(w)` is a decrease (`StepMonoV3`).
- What is left on the route.
  - `StepMonoV3`. The engines prove the `o`-version inside the root comparison (`root_N2` takes `∀ i < r + L, σ.o i ≤ ρ.o i`); the `v`-version is not exported.
  - `SibCopyU4`. Expected from the copy facts (`CopyFacts`: `v_N(i + L) = shf V V′ (v_P(i))` on guarded columns, equal on the others, `P = M[n − 1]`), the sibling comparison of `P` (induction on `n`), and the monotonicity of `shf`. For `t = 2` the copy roots have row 2 = 0, so no pair of this lemma has a copy root as `w`. For `t = 0` the pairs of consecutive copy roots occur: `v_N(r + kL) = v_P(r + (k − 1)L) ≤ v_N(r + (k − 1)L)` (copy, then the drop lemma). Not written in Lean.
  - The local form `ExpOutV3S 2`.
- Measurement of the route (`probes/route.py`, `N = M[n]`, `n = 2, 3`, `P = M[n − 1]`; the run on the 79 sets, at most 3,000 matrices of each, was not finished when this was written: see `probes/route_cap3000.log`). It checks: for every `i < x`, `v_N(i) ≤ v_M(i)` and `o_N(i) ≤ o_M(i)`; for the residual pairs with `w < x`: the pair is a pair of `M`, `v_N(u) = v_M(u)`, `v_N(w) ≤ v_M(w)`; for the pairs with `x ≤ w`: a copy-root pair has `u = w − L`, `v_N(w) = v_P(w − L)`, `v_P(u) ≤ v_N(u)`; a pair inside a copy has `u ≥ x` and is the shift of a pair of `P`.
- Routes that failed.
  - (1) Transferring `S1` to values by induction on the length is circular.
  - (2) "Subtrees of the same shape have the same value" is false: the upgrade of the last column depends on the next column.
  - (3) Comparing the subtree of `w` with the subtree of `u` through a third standard matrix in which the subtree of `u` is deleted or doubled: the standardness of that matrix is not available (`Std` is defined by expansions only), and the monotonicity goes in the wrong direction for `u` when `w − 1` upgrades to `w` (outside the inflation case this dependence does not exist).
  - (4) Induction on the length of the matrix: it reduces the statement to the pairs whose `w` has the last column in its bump part, which is the statement at a step matrix again.
- Probes: `probes/common.py` (imports), `classes.py`, `resid4.py`, `route.py`, `check_examples.py`, `shape2.py`, `small_instances.py`. Earlier: `tmp/claude/measure_sibv.py`, `tmp/claude/sibcolu3_shape.py`, `tmp/claude/sibcol_exp.py`.
