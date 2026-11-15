[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t2-below

the seed columns of `M[n]` before `x` (`T2BelowAtV3U2`)

Status: 🚨 open

## Lemma

At a step of type `t = 2`, for `n ≥ 2` (with `Good3` of `M[m]` for `1 ≤ m < n`), every valuation `σ` of `N = M[n]` whose values at the columns `≥ x` are in standard form:

- at the seed column `p`: `RClaimU U ρ σ p` for every set `U` of path levels of `p`, and `REr X X′` when the argument of `o(p)` changes from `X` to `X′`,
- at the seed column `p`: `o_N(p) ◁ o_M(p)`, `o_N(p)` is in standard form, and the values of the counted children of `p` in `N` do not increase from left to right,
- if `q = P_0(x) ≠ r`: `o_N(q)` is in standard form, and the values of the counted children of `q` in `N` do not increase from left to right,
- `AbsWNxU M N x ρ σ` and `NotBumpKidXU M N x ρ σ` (as in `t0-absorb`).

Lean: `T2BelowAtV3U2`, `T2BelowResXU2` (`V3T2BelowNarrow.lean`), `T2Seed` (`V3ExpT2BA.lean`), `good_below_of` (`V3ExpT2BX.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Measured with 0 failures on the 86 sets. Not proved.
- The columns before `x` that are not seeds are handled by `good_below_of`: outside the dependency set the values equal those of `M`, inside they are related by `◁`.
- The seed facts are premises of that analysis. An earlier note (for the case C) records that separating "calls of lower rank than `o(r)`" from the rest would remove this dependence, at the cost of a large rewrite of the rank induction. It was not done.
