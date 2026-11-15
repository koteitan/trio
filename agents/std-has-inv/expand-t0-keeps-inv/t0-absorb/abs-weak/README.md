[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# abs-weak

at a column where the drop-side absorption fails: `AbsAt` in `M[n]` or one of the two shapes (`T0AbsWeakRes`)

Status: 🚨 open

## Lemma

At a step of type `t = 0`, let `τ` be a valuation of `T = M.take x`, `n ≥ 2`, `σ` a valuation of `N = M[n]`, and `i < r` a bump-type column where the drop-side absorption fails (some summand `q` of `v(P_1 i)` with `W_T(i) ≤ q < W_M(i)` does not satisfy `q ◁ W_M(i)`). Then `AbsAt M N i`, or `BadAbsShape M N ρ σ i`, or `UpgAbsShape M N ρ σ i`.

Lean: `T0AbsWeakRes`, `AbsDropAt` (`V3AT0Abs.lean`), `T0AbsWeakRes2`, `weak_of_absDrop_fail` (`V3AT0AbsWeak.lean`), `hAbsU_of_mono_weak`, `hAbsU_of3` (`V3AT0NotBump.lean`), `BadAbsShape` (`WfAbsWEta.lean`), `UpgAbsShape` (`V3AbsUpgShape.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- The statement is the first field of `T0AbsWU` restricted to the columns where the drop side fails. That field was measured on all 86 sets with 0 failures (see the parent).
- How often the premise holds (`../absorb.py`, the 79 sets below 100 MB, at most 10,000 matrices each, 112,654 steps): the drop-side absorption fails at 23 columns (46 instances with `n = 2, 3`), none of them a seed column of `t0-seeds` in this sample. In 44 instances `AbsAt M N i` holds and `BadAbsShape` holds too; in 2 `AbsAt` fails and `BadAbsShape` holds. In the earlier sample (`../absorb_cap3000.log`) there are also 2 instances where `AbsAt` holds and `UpgAbsShape` holds. On all matrices of the 79 sets there is one seed column where the drop side fails (the 38-column matrix in `t0-seeds`); there `AbsAt M N` holds.
- In most instances the failing summand is below `W_N(i)`, so the window of `AbsAt` is empty: `AbsAt` holds although the drop side fails.
- On all 86 sets `AbsAt M N i` fails at `t = 0` in 2 instances (a 39-column and a 38-column matrix, `n = 2`; `tmp/codex/inv3v3_inputs_full_20261101.jsonl`). In both the failing column `i` is two levels above `g = P_0(r)`: its bump child is the parent of `g`. Smallest matrix where the drop side fails (37 columns): `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,1)(11,2,0)(9,2,1)(10,2,1)(11,1,0)(12,1,0)(12,0,0)(13,1,1)(14,1,1)(10,2,0)(11,3,1)(12,3,1)(13,1,0)(14,1,0)(15,0,0)`, `i = 32`.
- What the drop inputs give at such a column, proved in Lean (`weak_of_absDrop_fail`): the field `ab` of `HDropInputsV3` (`BumpAbsCB2`; its side conditions hold at `t = 0` because `v(x) = 0`) has two alternatives, the drop-side absorption or the weak route of `PV2` at `i`. So where the drop side fails, `WkVA (v_T(i)) (v_M(i))` and `WCSP2 M ρ i (v_T(i))` hold, and `i` has no counted child in `M` (`CL M i = []`: the other alternatives of `CntX` need `i = x − 1`, or allow only `x` as a counted child, and `x` is a child of `r`). The last fact is one field of both shapes; the other fields of the shapes are not derived. `T0AbsWeakRes2` is `T0AbsWeakRes` with these three facts as premises, and `hAbsU_of3` proves `hAbsU` from `HDropInputsV3`, `T0BumpMono`, `T0AbsWeakRes2`.
- Not examined: why one of the shapes holds at these columns when `AbsAt M N i` fails. In the measured instances `BadAbsShape` holds at almost every column where the drop side fails, also when `AbsAt M N i` holds.
