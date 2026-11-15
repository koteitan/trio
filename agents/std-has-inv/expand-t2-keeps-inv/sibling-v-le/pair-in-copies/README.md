[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# pair-in-copies

at a step of type `t = 1`, for a sibling pair of `M[n]` that reaches the copies, `v_N(w) ≤ v_N(u)` (`SibCopyU1`)

Status: 🚨 open

## Lemma

At a step (`StepCtx3 M ρ rk`) whose last column `x` has type `t = 1`, with `SibColW M ρ`, let `n ≥ 2` and `σ` be a valuation of `N = M[n]` with `Inv3V3`. Let `u < w` be children of `p` in `N` with the hypotheses of `SibColU4` in `N`: no child of `p` between them, `col u = col w ≠ bump N p`, not both counted, `w` has a bump child that has a child, and not (`w − 1` upgrades to `w` and `u` is topped). If `x ≤ w`, then `σ.v w ≤ σ.v u`.

Lean: `SibCopyU1`, `sibCopyU12_of_1`, `sibCopy_t2_step`, `sibColW_expand_t2` (`V3ASibCopy2.lean`); `SibCopyU12`, `sibCopyU4_of_12`, `sibCopy_t0` (`V3ASibCopy0.lean`); `SibCopyU4`, `SibCopyV3`, `sibStepV3_of_U4` (`V3ASibStep.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- `x ≤ w` means that `w` is a column of the copies `1, …, n − 1` of the bad part (`N = M.take r ++ B_0 ++ … ++ B_{n−1}`, `B_0 = M[r..x)`, `x = r + L`).
- Measured (`../route.py`, `../route_cap3000.log`, the 79 sets other than the 7 large ones, at most 3,000 matrices of each, `n = 2, 3`, `P = M[n − 1]`; 0 failures). Pairs with a copy root as `w`: only at `t = 0` (1,410); there `u = w − L`, `v_N(w) = v_P(w − L)`, `v_P(u) ≤ v_N(u)`. Pairs with `w` inside a copy: `t = 0` 900, `t = 1` 2,660, `t = 2` 792; in all of them `u ≥ x` and `(u − L, w − L)` is an adjacent same-column pair of `P`.
- Proved at `t = 0` (`sibCopy_t0`, for every adjacent same-column pair with `x ≤ w`): the values of `N` are explicit (`t0_vals`, `V3T0V.lean`): in a copy `k < n − 1`, `σ.v (r + kL + q) = ρ.v (r + q)`; in the last copy, `σ.v (r + (n − 1)L + q) = ρ′.v (r + q)` with `ρ′` the valuation of `M.take x`. A pair below a copy column is the shift of a pair of `M` (`k < n − 1`) or of `M.take x` (`k = n − 1`), by `children_copy0` and `col_copy0` (`V3T0S.lean`); the comparison comes from `SibColW M` or from `sibColW_prefix`. A pair of copy roots (`children_g0`) has `v_N(w) ∈ {ρ.v r, ρ′.v r}` and `v_N(u) = ρ.v r`, and `ρ′.v r ≤ ρ.v r` is the drop lemma.
- Proved at `t = 2` (`sibCopy_t2_step`, `sibColW_expand_t2`, by induction on `n`). With `P = M[n − 1]`: the copy root `x` has row 2 = 0 and is not the `w` of a pair of this lemma. A pair with `x < w` is the shift by `L` of a pair `(u′, w′)` of `P` (`children_shift2`, `copyP_not_child2`), with the same column and the same guard in `P` (`col_copy2`, `SibDec` of `P`, `le1_window`). The copy facts (`copy_facts_gexp`, with `t2CopyResV3`, `t2GuardKids_gexp`, `t2RootKids_gexp`) give `v_N(i + L) = shf V V′ (v_P(i))` on guarded columns and `v_N(i + L) = v_P(i)` on the others; `shf_lt_shf` gives the claim from the comparison of `P`. The comparison of `P` is `sibColW_prefix` for `n = 2` and the induction hypothesis for `n ≥ 3` (`Inv3V3` of `P` from `expOutV3S_2`).
- Expected proof at `t = 1`, not written in Lean: the same plan as at `t = 2`, with `d1 = 0` (no shift of the values: `v_N(i + L) = v_P(i)` for `i ≥ r`).
- Material for `t = 1`, read in the source and not used yet. In the case `q = r` the chain returns the equality of `v` off the dependency set (see `../pair-before-copies`); the structure of the copies is in `V3Copy1.lean` to `V3Copy5.lean` (`col_copy`, `par1_copy`, `upg_copy`, `isUpg_copy`, `topped_copy`, `cons_copy`). That the values in the copies are the shifted values of `P` is used inside the chains through the glued valuation (`glueZ`, `shiftV`; `E1_M`, `WfQnL5.lean`) and is not exported.
- The hypothesis `SibColW M ρ` and the context are available because the lemma is used inside the induction with the joint invariant (`inv3V3_sib_all`, `V3ASibCarry.lean`).
