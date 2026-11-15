[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# pair-in-copies

at a step of type `t = 1`, for a sibling pair of `M[n]` that reaches the copies, `v_N(w) ≤ v_N(u)` (`SibCopyU1`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

At a step (`StepCtx3 M ρ rk`) whose last column `x` has type `t = 1`, with `SibColW M ρ`, let `n ≥ 2` and `σ` be a valuation of `N = M[n]` with `Inv3V3`. Let `u < w` be children of `p` in `N` with the hypotheses of `SibColU4` in `N`: no child of `p` between them, `col u = col w ≠ bump N p`, not both counted, `w` has a bump child that has a child, and not (`w − 1` upgrades to `w` and `u` is topped). If `x ≤ w`, then `σ.v w ≤ σ.v u`.

Proved from `StepMonoSib1`: `sibCopyU1_of_mono` (`V3ASibCopy1.lean`). `StepMonoSib1` follows from the other residuals (`stepMonoSib1_of_N`, `stepMonoSib1N_of_qn`: the sibling `pair-before-copies` and the case `P_0(x) = P_1(x)`).

Lean: `sibCopyU1_of_mono`, `sibCopy_t1_step`, `sibColW_expand_t1`, `copy_vals_t1`, `v_stable_of_read`, `gexp_take_prev` (`V3ASibCopy1.lean`); `SibCopyU1`, `sibCopyU12_of_1`, `sibCopy_t2_step`, `sibColW_expand_t2` (`V3ASibCopy2.lean`); `SibCopyU12`, `sibCopyU4_of_12`, `sibCopy_t0` (`V3ASibCopy0.lean`); `SibCopyU4`, `SibCopyV3`, `sibStepV3_of_U4` (`V3ASibStep.lean`)

## Tree

No children.

Depends on (not a child): [pair-before-copies](../pair-before-copies/README.md), [frame-holds](../../../frame-holds/README.md), [drop-keeps-inv](../../../drop-keeps-inv/README.md), [t1-qr-inputs](../../../expand-t1-keeps-inv/t1-qr-inputs/README.md), [t1-qn-inputs](../../../expand-t1-keeps-inv/t1-qn-inputs/README.md)

## Points

- `x ≤ w` means that `w` is a column of the copies `1, …, n − 1` of the bad part (`N = M.take r ++ B_0 ++ … ++ B_{n−1}`, `B_0 = M[r..x)`, `x = r + L`).
- Measured (`../route.py`, `../route_cap3000.log`, the 79 sets other than the 7 large ones, at most 3,000 matrices of each, `n = 2, 3`, `P = M[n − 1]`; 0 failures). Pairs with a copy root as `w`: only at `t = 0` (1,410); there `u = w − L`, `v_N(w) = v_P(w − L)`, `v_P(u) ≤ v_N(u)`. Pairs with `w` inside a copy: `t = 0` 900, `t = 1` 2,660, `t = 2` 792; in all of them `u ≥ x` and `(u − L, w − L)` is an adjacent same-column pair of `P`.
- Proved at `t = 0` (`sibCopy_t0`, for every adjacent same-column pair with `x ≤ w`): the values of `N` are explicit (`t0_vals`, `V3T0V.lean`): in a copy `k < n − 1`, `σ.v (r + kL + q) = ρ.v (r + q)`; in the last copy, `σ.v (r + (n − 1)L + q) = ρ′.v (r + q)` with `ρ′` the valuation of `M.take x`. A pair below a copy column is the shift of a pair of `M` (`k < n − 1`) or of `M.take x` (`k = n − 1`), by `children_copy0` and `col_copy0` (`V3T0S.lean`); the comparison comes from `SibColW M` or from `sibColW_prefix`. A pair of copy roots (`children_g0`) has `v_N(w) ∈ {ρ.v r, ρ′.v r}` and `v_N(u) = ρ.v r`, and `ρ′.v r ≤ ρ.v r` is the drop lemma.
- Proved at `t = 2` (`sibCopy_t2_step`, `sibColW_expand_t2`, by induction on `n`). With `P = M[n − 1]`: the copy root `x` has row 2 = 0 and is not the `w` of a pair of this lemma. A pair with `x < w` is the shift by `L` of a pair `(u′, w′)` of `P` (`children_shift2`, `copyP_not_child2`), with the same column and the same guard in `P` (`col_copy2`, `SibDec` of `P`, `le1_window`). The copy facts (`copy_facts_gexp`, with `t2CopyResV3`, `t2GuardKids_gexp`, `t2RootKids_gexp`) give `v_N(i + L) = shf V V′ (v_P(i))` on guarded columns and `v_N(i + L) = v_P(i)` on the others; `shf_lt_shf` gives the claim from the comparison of `P`. The comparison of `P` is `sibColW_prefix` for `n = 2` and the induction hypothesis for `n ≥ 3` (`Inv3V3` of `P` from `expOutV3S_2`).
- Proved at `t = 1` (`sibCopy_t1_step`, `sibColW_expand_t1`, by induction on `n`), given `StepMonoSib1` (needed for the comparison of `P = M[n − 1]` when `n ≥ 3`). The values of the copy columns are those of `P`: `σ(r + L + a) = ρP(r + a)` for `a < (n − 1)L` (`copy_vals_t1`). Its proof: the valuation that is `σ` before `x` and the shifted `ρP` from `x` on satisfies the equations of the copy columns (`cons_copy` for the glued valuation, then `oRhs_congr`, `vRhs_congr`; the reads of a copy column are copy columns or columns at or before `r`, by `par1_copy`, `par1_root`, `upg_copy`, `upg_root`, `children_shift`), and `agree_of_eqs` identifies it with `σ`. The columns at or before `r` that the copies read have the same `v` in `N` and `P`: a column read as `P_1(d)` or as an ancestor upgrade target of `d` keeps its `v` in every prefix that contains `d` (`v_stable_of_read`: by `chg_struct` a changed `v` has no `P_1`-child, and `no_anc_upg`), and `P` is a prefix of `N` (`gexp_take_prev`). A pair with `x < w` is the shift of a pair of `P` with the same column (`parP_ge`, `children_shift`, `col_copy`). No pair has the copy root `x` as `w`: `u` and `x` would be adjacent children of `q` in `M`, and `SibDec` of `M` contradicts `e1(r) < e1(x)`.
- The hypothesis `SibColW M ρ` and the context are available because the lemma is used inside the induction with the joint invariant (`inv3V3_sib_all`, `V3ASibCarry.lean`).
- The three copy steps read only `Cons`, `Good3`, `Rk` of the invariant, `v′(i) ≤ v(i)` from the drop lemma, the passage of the invariant to prefixes, and at `t = 2` the boundary facts `T2CopyResE`. They are stated for an arbitrary invariant in `V3ASibKW.lean` (`KW.sibCopy_t0`, `KW.sibCopy_t1_step`, `KW.sibCopy_t2_step`); see the parent for why (the present `Inv3V3` fails at a standard matrix).
