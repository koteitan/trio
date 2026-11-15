[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-mono

the bump term of a bump-type column before `r` grows from `M.take x` to `M[n]` (`T0BumpMono`)

Status: 🚨 open

## Lemma

At a step of type `t = 0`, for every valuation `τ` of `T = M.take x`, every `n ≥ 2`, every valuation `σ` of `N = M[n]` and every bump-type column `i < r` (rows 1 and 2 nonzero): `W_T(i) ≤ W_N(i)`, where `W(i) = bumpW = ω^(1 + the bump terms of i)`.

`T` is the prefix `N.take x` of `N`.

Lean: `T0BumpMono` (`V3T0AbW.lean`), `bumpW_prefix_le`, `t0_mono_seedG`, `t0_mono_seedP` (`V3AT0SeedMono.lean`), `T0OMonoDep`, `t0BumpMono_of_oMono` (`V3AT0BumpMono.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Measured with 0 failures (`../absorb.py`, the 79 sets below 100 MB, at most 10,000 matrices each, 112,654 steps, `n = 2, 3`; log `../absorb_cap10000.log`): 2,449,888 column instances; `W_T(i) ≠ W_M(i)` at 139,315 of the 1,224,944 columns.
- Proved in Lean, with no open lemma, at the two seed columns of [t0-seeds](../../t0-seeds/README.md): `g` when `r` is its bump child (`t0_mono_seedG`), `p` when `g` is its bump child (`t0_mono_seedP`). There the values under the bump children do not pass through a column that depends on `x`.
- General tool (`bumpW_prefix_le`): for a prefix `N.take k` with valuation `τ` and `N` with valuation `σ`, `bumpW (N.take k) τ i ≤ bumpW N σ i` if `τ.o e ≤ σ.o e` for the children `e < k` of the bump children of `i`, and the values `σ.o e` under the bump children are in standard form.
- Reduction, proved in Lean (`t0BumpMono_of_oMono`): `T0BumpMono` follows from `T0OMonoDep`: for every `e < r` whose `o` depends on `x` (`DepX M x true e`), `o_T(e) ≤ o_N(e)` and `o_N(e)` is in standard form. The other columns are known: before `r` and not dependent, `o_N = o_M ≥ o_T`; in the first copy, `o_N(r) = omid ≥ o_T(r)` and `o_N(r + q) = o_M(r + q) ≥ o_T(r + q)`.
- `T0OMonoDep` measured with 0 failures (`../omono.py`, the same 16 sets): `o_T(e) ≤ o_N(e)` at all 231,626 instances of a column `e < r` whose `o` differs between `T`, `M`, `N`; also `v_T(e) ≤ v_N(e)` at 45,542 instances.
- Circularity to avoid: `T0OMonoDep` contains "`o_N(e)` is in standard form" for the dependent columns. The existing engines (`t0_otdG2U`) prove this with `hAbsU` as an input. A proof of `T0OMonoDep` cannot call them; it has to run its own induction along the dependencies (standard form, `◁`, and `o_T ≤ o_N` together), where the absorption at a bump-type column comes from the columns of lower rank.
- Route (not started): an induction over the rank of the calls as in `t0_dep_lhdU` (`V3T0DepAbsU.lean`). At an `o` frame, `o = ψ_v(spArg(v, 0, S))`: a larger `v` gives a larger `o` at once (the order compares the subscript first); with equal `v` only the last dependent counted child changes, and one needs that `step` is monotone in the child. At a bump-type `v` frame the monotonicity is `bumpW_prefix_le`. Base: `o_T(g)` and `o_N(g)` have the forms `ψ_{v(g)}(spArg(B, o_T(r)))` and `ψ_{v(g)}(spArg(spArg(B, omid·m), o_T(r)))` (`t0_S1_core`, `V3AT0S1.lean`), so the base needs that `step` is monotone in the state. Brute force on terms (`mono_terms.py`, singles of size ≤ 5, `v` of size ≤ 3, state of size ≤ 5, both frames standard, the summands of the state at least the child; log `mono_terms_5_3_5.log`): monotone in the state in all 6,684,581 pairs; monotone in the child is false in general (20,134 of 6,206,381 pairs, e.g. `v = 0`, state `0`, children `ψ_0(Ω_2) < ψ_1(1)`, where the smaller child triggers with a larger `H`), and true in all 1,842,876 pairs with equal subscripts. The sizes 8–9 asked by the working rules are not reached. So the step in the child needs the fact that the two values of the child have the same subscript, or the matrix facts about a child whose `v` changes.
- The earlier general form `HBumpExt` (`V3BumpExt.lean`): `bumpW (K.take k) τ i ≤ bumpW K σ i` for every standard `K` and every prefix. Its one-column case is `bumpW_take_le` (`V3DropPres.lean`), proved from the drop conclusion of the longer matrix. The prefixes of `N` between `M.take x` and `N` are not available in the induction of `inv3V3_all`, so the chain of one-column drops cannot be used.
