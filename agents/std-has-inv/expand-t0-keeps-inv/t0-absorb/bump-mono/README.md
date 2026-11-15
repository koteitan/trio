[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-mono

the bump term of a bump-type column before `r` grows from `M.take x` to `M[n]` (`T0BumpMono`)

Status: 🚨 open

## Lemma

At a step of type `t = 0`, for every valuation `τ` of `T = M.take x`, every `n ≥ 2`, every valuation `σ` of `N = M[n]` and every bump-type column `i < r` (rows 1 and 2 nonzero): `W_T(i) ≤ W_N(i)`, where `W(i) = bumpW = ω^(1 + the bump terms of i)`.

`T` is the prefix `N.take x` of `N`.

Lean: `T0BumpMono` (`V3T0AbW.lean`), `bumpW_prefix_le`, `t0_mono_seedG`, `t0_mono_seedP` (`V3AT0SeedMono.lean`), `T0OMonoDep`, `t0BumpMono_of_oMono` (`V3AT0BumpMono.lean`), `step_mono_state`, `step_mono_child`, `step_mono_leaf` (`V3AT0StepMono.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Measured with 0 failures (`../absorb.py`, the 79 sets below 100 MB, at most 10,000 matrices each, 112,654 steps, `n = 2, 3`; log `../absorb_cap10000.log`): 2,449,888 column instances; `W_T(i) ≠ W_M(i)` at 139,315 of the 1,224,944 columns.
- Proved in Lean, with no open lemma, at the two seed columns of [t0-seeds](../../t0-seeds/README.md): `g` when `r` is its bump child (`t0_mono_seedG`), `p` when `g` is its bump child (`t0_mono_seedP`). There the values under the bump children do not pass through a column that depends on `x`.
- General tool (`bumpW_prefix_le`): for a prefix `N.take k` with valuation `τ` and `N` with valuation `σ`, `bumpW (N.take k) τ i ≤ bumpW N σ i` if `τ.o e ≤ σ.o e` for the children `e < k` of the bump children of `i`, and the values `σ.o e` under the bump children are in standard form.
- Reduction, proved in Lean (`t0BumpMono_of_oMono`): `T0BumpMono` follows from `T0OMonoDep`: for every `e < r` whose `o` depends on `x` (`DepX M x true e`), `o_T(e) ≤ o_N(e)` and `o_N(e)` is in standard form. The other columns are known: before `r` and not dependent, `o_N = o_M ≥ o_T`; in the first copy, `o_N(r) = omid ≥ o_T(r)` and `o_N(r + q) = o_M(r + q) ≥ o_T(r + q)`.
- `T0OMonoDep` measured with 0 failures (`../omono.py`, the same 16 sets): `o_T(e) ≤ o_N(e)` at all 231,626 instances of a column `e < r` whose `o` differs between `T`, `M`, `N`; also `v_T(e) ≤ v_N(e)` at 45,542 instances.
- Circularity to avoid: `T0OMonoDep` contains "`o_N(e)` is in standard form" for the dependent columns. The existing engines (`t0_otdG2U`) prove this with `hAbsU` as an input. A proof of `T0OMonoDep` cannot call them; it has to run its own induction along the dependencies (standard form, `◁`, and `o_T ≤ o_N` together), where the absorption at a bump-type column comes from the columns of lower rank.
- Route (not started; a plan, none of its steps is verified): do not prove `T0OMonoDep` after the engine, but inside it. Copy the dependency engines `t0_dep_lhdU` and `t0_dep_otSU0` (`V3T0DepAbsU.lean`, `V3T0DepAbsUOT.lean`) with two changes: add `τ.o i ≤ σ.o i` and `τ.v i ≤ σ.v i` to the claim at each call, and replace the input `hAbsX` (`AbsAt M N i` or a bad column, for all columns at once) by the drop-side form (`AbsDropAt M x ρ τ i` or a bad column); at a bump-type column `i` the engine then gets `AbsAt M N i` from `absAt_of_drop_mono` and `bumpW_prefix_le`, using the claim at the calls of lower rank under the bump children of `i`. The new monotonicity cases, by the constructors of `DepX`:
  - `ochild` with the child `r` (the base at `g`): `o_T(g) = ψ_{v(g)}(spArg(B, o_T(r)))` and `o_N(g) = ψ_{v(g)}(spArg(spArg(B, omid·m), o_T(r)))` (`t0_S1_core`, `V3AT0S1.lean`), so one needs that one step of `spArg` is monotone in the state,
  - `ochild` with a child `c < r`: only the last counted child changes; if `v(c)` does not depend on `x`, the two values of `o(c)` have the same subscript and one needs that a step is monotone in the child for equal subscripts; if `v(c)` depends on `x`, `c` has no counted child and `o(c) = ψ_{v(c)}(0)` on both sides, a leaf that never triggers,
  - `ov`: `o(i) = ψ_{v(i)}(0)` on both sides,
  - `vpar`, `vupg`: `add` is monotone in both arguments; for `vupg` the last summand of `v(k)` is the bump term of `k` (`last_v_bumpW`, `V3ExpT1L.lean`),
  - `vbump`: `bumpW_prefix_le`.
- The three term lemmas of this route are proved in Lean (`V3AT0StepMono.lean`): one step is monotone in the state (`step_mono_state`, for a standard larger state and a standard child), monotone in the child for equal subscripts (`step_mono_child`), and monotone in the subscript of a leaf child (`step_mono_leaf`).
- Brute force on terms for the two statements about one step, done before the Lean proofs (`mono_terms.py`, both frames standard, the summands of the state at least the child):
  - monotone in the state: true in all 6,684,581 pairs with singles of size ≤ 5, `v` of size ≤ 3, states of size ≤ 5 (`mono_terms_5_3_5.log`), in all 6,779,053 pairs with singles ≤ 6, `v` ≤ 2, states ≤ 5 (`mono_terms_6_2_5_M1.log`), and in all 42,901,778 pairs with singles ≤ 5, `v` ≤ 2, states ≤ 6 (`mono_terms_5_2_6_M1.log`),
  - monotone in the child: false in general (20,134 of 6,206,381 pairs, e.g. `v = 0`, state `0`, children `ψ_0(Ω_2) < ψ_1(1)`, where the smaller child triggers with a larger `H`); true in all 1,842,876 pairs with equal subscripts.
  - The sizes 8–9 asked by the working rules are not reached.
- The earlier general form `HBumpExt` (`V3BumpExt.lean`): `bumpW (K.take k) τ i ≤ bumpW K σ i` for every standard `K` and every prefix. Its one-column case is `bumpW_take_le` (`V3DropPres.lean`), proved from the drop conclusion of the longer matrix. The prefixes of `N` between `M.take x` and `N` are not available in the induction of `inv3V3_all`, so the chain of one-column drops cannot be used.
