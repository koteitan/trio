[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# abs-weak

at a column where the drop-side absorption fails: `AbsAt` in `M[n]` or one of the two shapes (`T0AbsWeakRes`, `T0AbsWeakRes3`)

Status: 🚨 open

## Lemma

At a step of type `t = 0`, let `τ` be a valuation of `T = M.take x`, `n ≥ 2`, `σ` a valuation of `N = M[n]`, and `i < r` a bump-type column where the drop-side absorption fails (some summand `q` of `v(P_1 i)` with `W_T(i) ≤ q < W_M(i)` does not satisfy `q ◁ W_M(i)`). Then `AbsAt M N i`, or `BadAbsShape M N ρ σ i`, or `UpgAbsShape M N ρ σ i`.

It is enough to prove this at the columns `i` whose `v` depends on `x` (`DepX M x false i`), with the facts of the weak route as premises: `WkVA (v_T(i)) (v_M(i))`, `WCSP2 M ρ i (v_T(i))`, `CL M i = []` (`T0AbsWeakRes3`; `hT0_of_R3` gives `hSeeds` and `hAbsU` from `HDropInputsV3`, this statement and the two seed residuals).

Lean: `T0AbsWeakRes`, `AbsDropAt` (`V3AT0Abs.lean`), `T0AbsWeakRes2`, `weak_of_absDrop_fail` (`V3AT0AbsWeak.lean`), `T0AbsWeakRes3`, `bumpW_N_eq_nodep`, `absAt_of_bumpW_eq`, `t0AbsWeakRes2_of3`, `hT0_of_R3` (`V3AT0AbsDep.lean`), `hAbsU_of_seeds_weak`, `hAbsU_of_seeds_weak2` (`V3AT0AbsFin.lean`), `BadAbsShape` (`WfAbsWEta.lean`), `UpgAbsShape` (`V3AbsUpgShape.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- The statement is the first field of `T0AbsWU` restricted to the columns where the drop side fails. That field was measured on all 86 sets with 0 failures (see the parent).
- How often the premise holds (`../absorb.py`, the 79 sets below 100 MB, at most 10,000 matrices each, 112,654 steps): the drop-side absorption fails at 23 columns (46 instances with `n = 2, 3`), none of them a seed column of `t0-seeds` in this sample. In 44 instances `AbsAt M N i` holds and `BadAbsShape` holds too; in 2 `AbsAt` fails and `BadAbsShape` holds. In the earlier sample (`../absorb_cap3000.log`) there are also 2 instances where `AbsAt` holds and `UpgAbsShape` holds. On all matrices of the 79 sets there is one seed column where the drop side fails (the 38-column matrix in `t0-seeds`); there `AbsAt M N` holds.
- In most instances the failing summand is below `W_N(i)`, so the window of `AbsAt` is empty: `AbsAt` holds although the drop side fails.
- On all 86 sets `AbsAt M N i` fails at `t = 0` in 2 instances (a 39-column and a 38-column matrix, `n = 2`; `tmp/codex/inv3v3_inputs_full_20261101.jsonl`). In both the failing column `i` is two levels above `g = P_0(r)`: its bump child is the parent of `g`. Smallest matrix where the drop side fails (37 columns): `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,1)(11,2,0)(9,2,1)(10,2,1)(11,1,0)(12,1,0)(12,0,0)(13,1,1)(14,1,1)(10,2,0)(11,3,1)(12,3,1)(13,1,0)(14,1,0)(15,0,0)`, `i = 32`.
- What the drop inputs give at such a column, proved in Lean (`weak_of_absDrop_fail`): the field `ab` of `HDropInputsV3` (`BumpAbsCB2`; its side conditions hold at `t = 0` because `v(x) = 0`) has two alternatives, the drop-side absorption or the weak route of `PV2` at `i`. So where the drop side fails, `WkVA (v_T(i)) (v_M(i))` and `WCSP2 M ρ i (v_T(i))` hold, and `i` has no counted child in `M` (`CL M i = []`: the other alternatives of `CntX` need `i = x − 1`, or allow only `x` as a counted child, and `x` is a child of `r`). The last fact is one field of both shapes; the other fields of the shapes are not derived. `T0AbsWeakRes2` is `T0AbsWeakRes` with these three facts as premises, and `hAbsU_of_seeds_weak2` proves `hAbsU` from `HDropInputsV3`, `hSeeds`, `T0AbsWeakRes2`.
- Only the columns whose `v` depends on `x` matter, proved in Lean (`bumpW_N_eq_nodep`, `t0AbsWeakRes2_of3`): if `v(i)` does not depend on `x` (`¬ DepX M x false i`), no `o` under a bump child of `i` depends on `x`, and for `i = g` the column `r` is not a bump child of `g`, so the roots of the copies contribute the term `0`; hence `W_N(i) = W_M(i)` and the window `[W_N, W_M)` of `AbsAt` is empty. At a column with `DepX M x false i` of bump type the structure is known (`dv_shape`, `V3StructT1.lean`): `v(P_1 i)` does not depend on `x`, the last child `j` of `i` is its bump child, the last child `k` of `j` has an `o` that depends on `x`, and no other column under the bump children does.
- Measured (`weak_dep.py`, the 79 sets below 100 MB, at most 10,000 matrices each, 534,616 matrices, 112,654 steps, `n = 2, 3`; log `weak_dep_cap10000.log`): the drop-side absorption fails at a column in 23 steps, 46 instances; in all 46 `W_N(i) ≠ W_M(i)` and `v_N(i) ≠ v_M(i)` (so every measured failing column has a `v` that depends on `x`), and the conclusion of `T0AbsWeakRes3` holds: `AbsAt` and `BadAbsShape` in 44, not `AbsAt` and `BadAbsShape` in 2 (38-column matrix `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,1)(11,2,0)(9,2,1)(10,2,1)(11,1,0)(12,2,0)(12,2,0)(12,0,0)(13,1,1)(14,1,1)(10,2,0)(11,3,1)(12,3,1)(13,1,0)(14,2,0)(15,0,0)`, `n = 2`, `i = 33`, `r = 36`).
- Why this is left open. The premise is a statement about values: a summand `q` of `v(P_1 i)` that `W_M(i)` absorbs without `q ◁ W_M(i)`. The shapes were found by measurement on the families around the 36-column matrix (`WfAbsWEta.lean`); nothing in the drop inputs or in the structure lemmas connects such a summand with `P_0(i) = P_1(i)` or with the counted children of that parent. The same statement on the drop side is the field `ab` of [drop-keeps-inv](../../../drop-keeps-inv/README.md), an input there.
- Not examined: why one of the shapes holds at these columns when `AbsAt M N i` fails. In the measured instances `BadAbsShape` holds at almost every column where the drop side fails, also when `AbsAt M N i` holds.
