[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-mono

the values of the calls before `r` grow from `M.take x` to `M[n]` (`t0_mono_eng`, `t0_mono_base`)

Status: ✅ proved

## Lemma

At a step of type `t = 0`: `T = M.take x` with the valuation `τ` of the drop, `N = M[n]` (`n ≥ 2`) with a valuation `σ`, `g = P_0(r)`, `rk` the rank of the calls of `M`, `R0` a rank. Assume that for every call `(b, j)` with `j < r` and rank at most `R0` the value in `N` is in standard form and is at most the value in `M`. Then for every call `(b, i)` with `i < r` and rank at most `R0`:

`o_T(i) ≤ o_N(i)` (for `b = true`), `v_T(i) ≤ v_N(i)` (for `b = false`).

Consequence, used by the parent: for a bump-type column `i < r`, `W_T(i) ≤ W_N(i)` as soon as the calls of rank below `(false, i)` are in standard form in `N` and at most their values in `M`. The parent supplies these two premises inside its induction on the rank (`t0AbsWU_core`).

The statement for all columns at once without the two premises (`T0BumpMono`: `W_T(i) ≤ W_N(i)` for every bump-type column `i < r`) holds on all samples; it is not proved in Lean in that form and no theorem uses it any more.

Lean: `t0_mono_eng`, `add_le_step` (`V3AT0OMono.lean`), `t0_mono_base`, `step_mono_mix` (`V3AT0OBase.lean`), `step_mono_state`, `step_mono_child`, `step_mono_leaf` (`V3AT0StepMono.lean`), `bumpW_prefix_le_full`, `bumpW_prefix_le`, `t0_mono_seedG_full`, `t0_mono_seedP_full` (`V3AT0SeedMono.lean`), `T0BumpMono` (`V3T0AbW.lean`), `T0OMonoDep`, `t0BumpMono_of_oMono` (`V3AT0BumpMono.lean`), `T0OMonoR` (`V3AT0AbsStrat.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- How it is proved (`t0_mono_eng`, strong induction on the rank; a call outside the dependency set `DepX` has its `N` value equal to its `M` value, which is at least the `T` value by the drop conclusion):
  - `v`, upgrade: `i` upgrades to `i + 1`, `v(i) = v(i + 1)` in `T` and in `N` (`v_upg_eq`), and `i + 1 < r` because `v(r)` does not depend on `x`,
  - `v`, bump type: `v(i) = v(P_1 i) + W(i)` with the same `v(P_1 i)` on both sides, and `W_T(i) ≤ W_N(i)` by `bumpW_prefix_le_full` from the calls under the bump children of `i`, which have lower rank,
  - `o` with a dependent `v`: `i` has no counted child, `o(i) = ψ_{v(i)}(0)` on both sides,
  - `o` whose last counted child `c < r` is dependent: the frame is `ψ_a(step(B, o(c)))` with the same subscript `a = v_M(i)` and the same state `B` in `T` and in `N`; if `v(c)` changes in `T`, `o_T(c)` is a leaf `ψ_w(0)` and `B + o_T(c) ≤ B + o_N(c) ≤ step(B, o_N(c))`; if not, both values of `o(c)` have the subscript `v_M(c)` and `step_mono_child` applies,
  - `o` at `g` with the counted child `r`: the base `t0_mono_base`.
- The base (`t0_mono_base`): `o_T(g) ≤ o_N(g)` when `r` is a counted child of `g` in `M`. `Lc` = the counted children of `g` before `r`. In `N` the counted children of `g` are `Lc`, the counted roots of the middle copies (value `omid`) and the root of the last copy (value `o_T(r)`).
  - If `r` is counted in `T`: `o_T(g) = ψ_a(step(B, o_T(r)))`, `o_N(g) = ψ_a(step(B₂, o_T(r)))` with `B₂ = spArg(B, the middle copies) ≥ B`; `step_mono_state`.
  - If `r` is not counted in `T`: the counted children of `g` in `T` are `Lc`. If `Lc` is empty, `o_T(g) = ψ_a(0)`. Otherwise, with `dl` the last element of `Lc`: `o_T(g) = ψ_a(step(B′, o_T(dl)))`, `o_N(g) = ψ_a(spArg(step(B′, o_M(dl)), …)) ≥ ψ_a(step(B′, o_M(dl)))`, and `o_T(dl) ≤ o_M(dl)` by the drop conclusion; `step_mono_mix` (a leaf, or the same subscript).
  - In both cases `v_T(g) = v_M(g)`: if `v(g)` changed, `g` would be topped in `T`, but its last child `r` is not a bump child.
- The second case of the base occurs. `r` is counted in `M` (not topped, because of its child `x`) and not counted in `T` when `r − 1` upgrades to `r` and `r` is topped after `x` is removed. Smallest example: `(0,0,0)(1,1,1)(2,1,0)(1,1,1)(2,0,0)` (standard; `r = 3`, `g = 0`); there `o_T(g) = ψ_0(ψ_{ψ_0(1)}(ψ_{ψ_0(1)}(0)))`, `o_N(g)` for `n = 2` is `ψ_0(ψ_{ψ_0(1)}(ψ_{ψ_0(1)}(0)) + ψ_{ψ_0(1)}(0))` (`base_case.py ex`).
- Measured (`base_case.py`, the 79 sets below 100 MB, a sample of at most 2,000 matrices each, 134,646 matrices, `n = 2, 3`; log `base_case_cap2000.log`): `r` is a counted child of `g` in 20,625 steps; counted in `T` in 20,062, not counted in `T` in 563; `o_T(g) ≤ o_N(g)` in all 41,250 instances.
- Measured before the proof (`../omono.py`, 16 sets, at most 3,000 matrices each; log `../omono_cap3000.log`): `o_T(e) ≤ o_N(e)` at all 231,626 instances of a column `e < r` whose `o` differs between `T`, `M`, `N`; `v_T(e) ≤ v_N(e)` at 45,542 instances. And (`../absorb.py`, the 79 sets, at most 10,000 matrices each, 112,654 steps; log `../absorb_cap10000.log`): `W_T(i) ≤ W_N(i)` in all 2,449,888 column instances; `W_T(i) ≠ W_M(i)` at 139,315 of the 1,224,944 columns.
- Why the premises about `N` are needed, and where they come from. The proof uses that the `N` values under the frames and bump children are in standard form (for `sumN`, `spArg`) and, at a frame, that the changed child stays below the earlier counted children (`o_N(c) ≤ o_M(c)`). The existing engines (`t0_otdG2U`) prove the standard forms with `hAbsU` as an input, and `hAbsU` is what the monotonicity is used for. The circle is cut by the rank: the parent runs an induction on the rank, gets the standard forms and the upper bounds below the rank of `(false, i)` from the rank-bounded engine `t0_dep_otSU0K` (`V3AT0EngK.lean`), and calls `t0_mono_eng` with `R0` = the rank of a call under a bump child of `i`.
- Earlier forms of the same statement, all proved sufficient in Lean and now superseded: `T0BumpMono` (used by `hAbsU_of3`), `T0OMonoDep` (`t0BumpMono_of_oMono`: `o_T(e) ≤ o_N(e)` and standard form at the dependent columns), `T0OMonoR` (`hAbsU_of_strat`: the same with the standard forms below the rank as a premise). `t0_mono_eng` proves the statement of `T0OMonoR` with the upper bounds `val_N ≤ val_M` as one more premise; the parent has them.
- At the two seed columns of [t0-seeds](../../t0-seeds/README.md) the monotonicity was proved earlier without any premise about `N` (`t0_mono_seedG_full`, `t0_mono_seedP_full`: `W_T ≤ W_N` and `v_T ≤ v_N` at `g` when `r` is its bump child, at `p` when `g` is its bump child). There the values under the bump children do not pass through a column that depends on `x`.
- General tool (`bumpW_prefix_le_full`): for a prefix `N.take k` with valuation `τ` and `N` with valuation `σ`, `bumpW (N.take k) τ i ≤ bumpW N σ i` if `τ.o e ≤ σ.o e` for the children `e < k` of the bump children of `i`, and the values under the bump children are in standard form; both bump terms are then in standard form.
- Term lemmas about one step of `spArg` (`V3AT0StepMono.lean`, `V3AT0OMono.lean`, `V3AT0OBase.lean`): monotone in the state (`step_mono_state`, for a standard larger state and a standard child), monotone in the child for equal subscripts (`step_mono_child`), monotone in the subscript of a leaf child (`step_mono_leaf`), `B + c ≤ step(B, c)` (`add_le_step`), monotone in a child that is a leaf or has the same subscript (`step_mono_mix`).
- False form: one step is not monotone in the child when the subscripts differ. Brute force on terms (`mono_terms.py`, both frames standard, the summands of the state at least the child): false in 20,134 of 6,206,381 pairs, e.g. `v = 0`, state `0`, children `ψ_0(Ω_2) < ψ_1(1)`, where the smaller child triggers with a larger `H`; true in all 1,842,876 pairs with equal subscripts. Monotone in the state: true in all 6,684,581 pairs with singles of size ≤ 5, `v` of size ≤ 3, states of size ≤ 5 (`mono_terms_5_3_5.log`), in all 6,779,053 pairs with singles ≤ 6, `v` ≤ 2, states ≤ 5 (`mono_terms_6_2_5_M1.log`), and in all 42,901,778 pairs with singles ≤ 5, `v` ≤ 2, states ≤ 6 (`mono_terms_5_2_6_M1.log`). This is why the proof never compares two frames whose changed children have different subscripts unless the smaller one is a leaf.
- The earlier general form `HBumpExt` (`V3BumpExt.lean`): `bumpW (K.take k) τ i ≤ bumpW K σ i` for every standard `K` and every prefix. Its one-column case is `bumpW_take_le` (`V3DropPres.lean`), proved from the drop conclusion of the longer matrix. The prefixes of `N` between `M.take x` and `N` are not available in the induction of `inv3V3_all`, so the chain of one-column drops cannot be used; the engine here compares `M.take x` and `M[n]` directly.
- Files: `gen_obase.py` generates `draft_V3AT0OBase.lean` from `obase_head.lean.in`, `obase_tail.lean.in` and lines 132–224 of `V3AT0S1.lean` (the counted children of `g` in `N` and their values).
