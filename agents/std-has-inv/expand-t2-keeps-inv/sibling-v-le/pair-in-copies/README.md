[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# pair-in-copies

for a sibling pair of `M[n]` that reaches the copies, `v_N(w) ≤ v_N(u)` (`SibCopyU4`)

Status: 🚨 open

## Lemma

At a step (`StepCtx3 M ρ rk`, last column `x ≠ (0,0,0)`) with `SibColW M ρ`, let `n ≥ 2` and `σ` be a valuation of `N = M[n]` with `Inv3V3`. Let `u < w` be children of `p` in `N` with the hypotheses of `SibColU4` in `N`: no child of `p` between them, `col u = col w ≠ bump N p`, not both counted, `w` has a bump child that has a child, and not (`w − 1` upgrades to `w` and `u` is topped). If `x ≤ w`, then `σ.v w ≤ σ.v u`.

Lean: `SibCopyU4`, `SibCopyV3`, `sibStepV3_of_U4` (`V3ASibStep.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- `x ≤ w` means that `w` is a column of the copies `1, …, n − 1` of the bad part (`N = M.take r ++ B_0 ++ … ++ B_{n−1}`, `B_0 = M[r..x)`, `x = r + L`).
- Measured (`../route.py`, `../route_cap3000.log`, the 79 sets other than the 7 large ones, at most 3,000 matrices of each, `n = 2, 3`, `P = M[n − 1]`; 0 failures). Pairs with a copy root as `w`: only at `t = 0` (1,410); there `u = w − L`, `v_N(w) = v_P(w − L)`, `v_P(u) ≤ v_N(u)`. Pairs with `w` inside a copy: `t = 0` 900, `t = 1` 2,660, `t = 2` 792; in all of them `u ≥ x` and `(u − L, w − L)` is an adjacent same-column pair of `P`.
- Expected proof, not written in Lean.
  - `t = 0`: the values of `N` are explicit (`t0_vals`, `t0_vals_ctx`, `V3T0V.lean`, `V3T0Col.lean`): in a copy `k < n − 1`, `σ.v (r + kL + q) = ρ.v (r + q)`; in the last copy, `σ.v (r + (n − 1)L + q) = ρ′.v (r + q)` with `ρ′` the valuation of `M.take x`. A pair inside a copy is the shift of a pair of `M` (`k < n − 1`) or of `M.take x` (`k = n − 1`); the comparison comes from `SibColW M` or from `sibColW_prefix`. A pair of copy roots has `v_N(w) ∈ {ρ.v r, ρ′.v r}` and `v_N(u) = ρ.v r`, and `ρ′.v r ≤ ρ.v r` is the drop lemma. The structure of the copies is in `V3T0S.lean` (`par0_copy0`, `children_copy0`, `col_copy0`, `upg_copy0`, `isUpg_copy0`, `topped_copy0`, `counted_copy0`).
  - `t = 2`: the copy roots have row 2 = 0 and are not the `w` of a pair of this lemma. For `w` inside a copy, the copy facts give `v_N(i + L) = shf V V′ (v_P(i))` on guarded columns and `v_N(i + L) = v_P(i)` on the others (`CopyFacts`, `copy_facts`, `V3ExpT2CF.lean`); the comparison of `P` (induction on `n`: `P` is `M.take x` for `n = 2`, an expansion of `M` otherwise) and the monotonicity of `shf` give the claim. The sibling comparison of `P` for `n − 1 ≥ 2` needs this lemma and `../pair-before-copies` at `n − 1`, so the proof is an induction on `n`.
  - `t = 1`: the same plan with the copy lemmas of `V3ExpT1A.lean` (`agree_copy`). Not examined.
- The monotonicity of `shf`, and where `CopyFacts` is instantiated in the `t = 2` engine, were not looked up.
- The hypothesis `SibColW M ρ` and the context are available because the lemma is used inside the induction with the joint invariant (`inv3V3_sib_all`, `V3ASibCarry.lean`).
