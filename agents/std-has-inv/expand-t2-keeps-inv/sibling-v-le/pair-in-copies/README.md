[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# pair-in-copies

at a step of type `t = 1` or `t = 2`, for a sibling pair of `M[n]` that reaches the copies, `v_N(w) ≤ v_N(u)` (`SibCopyU12`)

Status: 🚨 open

## Lemma

At a step (`StepCtx3 M ρ rk`) whose last column `x` has type `t = 1` or `t = 2`, with `SibColW M ρ`, let `n ≥ 2` and `σ` be a valuation of `N = M[n]` with `Inv3V3`. Let `u < w` be children of `p` in `N` with the hypotheses of `SibColU4` in `N`: no child of `p` between them, `col u = col w ≠ bump N p`, not both counted, `w` has a bump child that has a child, and not (`w − 1` upgrades to `w` and `u` is topped). If `x ≤ w`, then `σ.v w ≤ σ.v u`.

Lean: `SibCopyU12`, `sibCopyU4_of_12`, `sibCopy_t0` (`V3ASibCopy0.lean`); `SibCopyU4`, `SibCopyV3`, `sibStepV3_of_U4` (`V3ASibStep.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- `x ≤ w` means that `w` is a column of the copies `1, …, n − 1` of the bad part (`N = M.take r ++ B_0 ++ … ++ B_{n−1}`, `B_0 = M[r..x)`, `x = r + L`).
- Measured (`../route.py`, `../route_cap3000.log`, the 79 sets other than the 7 large ones, at most 3,000 matrices of each, `n = 2, 3`, `P = M[n − 1]`; 0 failures). Pairs with a copy root as `w`: only at `t = 0` (1,410); there `u = w − L`, `v_N(w) = v_P(w − L)`, `v_P(u) ≤ v_N(u)`. Pairs with `w` inside a copy: `t = 0` 900, `t = 1` 2,660, `t = 2` 792; in all of them `u ≥ x` and `(u − L, w − L)` is an adjacent same-column pair of `P`.
- Proved at `t = 0` (`sibCopy_t0`, for every adjacent same-column pair with `x ≤ w`): the values of `N` are explicit (`t0_vals`, `V3T0V.lean`): in a copy `k < n − 1`, `σ.v (r + kL + q) = ρ.v (r + q)`; in the last copy, `σ.v (r + (n − 1)L + q) = ρ′.v (r + q)` with `ρ′` the valuation of `M.take x`. A pair below a copy column is the shift of a pair of `M` (`k < n − 1`) or of `M.take x` (`k = n − 1`), by `children_copy0` and `col_copy0` (`V3T0S.lean`); the comparison comes from `SibColW M` or from `sibColW_prefix`. A pair of copy roots (`children_g0`) has `v_N(w) ∈ {ρ.v r, ρ′.v r}` and `v_N(u) = ρ.v r`, and `ρ′.v r ≤ ρ.v r` is the drop lemma.
- Expected proof at `t = 1, 2`, not written in Lean.
  - `t = 2`: the copy roots have row 2 = 0 and are not the `w` of a pair of this lemma. For `w` inside a copy, the copy facts give `v_N(i + L) = shf V V′ (v_P(i))` on guarded columns and `v_N(i + L) = v_P(i)` on the others (`CopyFacts`, `copy_facts`, `V3ExpT2CF.lean`); the comparison of `P` (induction on `n`: `P` is `M.take x` for `n = 2`, an expansion of `M` otherwise) and the monotonicity of `shf` give the claim. The sibling comparison of `P` for `n − 1 ≥ 2` needs this lemma and `../pair-before-copies` at `n − 1`, so the proof is an induction on `n`.
  - `t = 1`: the same plan with the copy lemmas of `V3ExpT1A.lean` (`agree_copy`). Not examined.
- Material for `t = 2`, read in the source and not used yet. `shf` is strictly monotone on standard terms `≥ V` (`shf_lt_shf`, `V3Subst.lean`). `CopyFacts` of `M[n]` over `M[n − 1]` is `copy_facts_gexp` (`V3ExpT2CG.lean`); its hypotheses are produced as in `V3PSeedSVG.lean`: `t2CopyResAll_holds` (gives `T2GuardVal`, `T2Base`, the two facts on `V′`), `t2GuardKids_gexp`, `t2RootKids_gexp`. The children of a copy column are the shifted children (`bump_copy_facts_gexp`). Not looked up: the parent of a copy column, the columns of the copies, and that two siblings with the same column in `N` have the same guard.
- Material for `t = 1`. In the case `q = r` the chain returns the equality of `v` off the dependency set (see `../pair-before-copies`); the structure of the copies is in `V3Copy1.lean` to `V3Copy5.lean` (`col_copy`, `par1_copy`, `upg_copy`, `isUpg_copy`, `topped_copy`, `cons_copy`). That the values in the copies are the shifted values of `P` is used inside the chains through the glued valuation (`glueZ`, `shiftV`; `E1_M`, `WfQnL5.lean`) and is not exported.
- The hypothesis `SibColW M ρ` and the context are available because the lemma is used inside the induction with the joint invariant (`inv3V3_sib_all`, `V3ASibCarry.lean`).
