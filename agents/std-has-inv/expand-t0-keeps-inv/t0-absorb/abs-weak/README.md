[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# abs-weak

at a column where the drop-side absorption fails: `AbsAt` in `M[n]` or one of the two shapes, and the parent of a bad column is not a bump child (`T0AbsWeakRes`, `T0NotBumpKid`)

Status: 🚨 open

## Lemma

At a step of type `t = 0`, `τ` a valuation of `T = M.take x`, `n ≥ 2`, `σ` a valuation of `N = M[n]`:

- `T0AbsWeakRes`: for a bump-type column `i < r` where the drop-side absorption fails (some summand `q` of `v(P_1 i)` with `W_T(i) ≤ q < W_M(i)` does not satisfy `q ◁ W_M(i)`): `AbsAt M N i`, or `BadAbsShape M N ρ σ i`, or `UpgAbsShape M N ρ σ i`,
- `T0NotBumpKid`: `NotBumpKidXU M N r ρ σ` — if `i` is in the bad set `BdXU` (the absorption `AbsAt M N i` fails and a shape holds, or `i` upgrades to such a column of the upgrade shape), then the parent of `i` is not a bump child.

Lean: `T0AbsWeakRes`, `T0NotBumpKid`, `AbsDropAt` (`V3AT0Abs.lean`), `BadAbsShape` (`WfAbsWEta.lean`), `UpgAbsShape`, `BdXU`, `NotBumpKidXU` (`V3AbsUpgShape.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Both statements follow from the two fields of `T0AbsWU`, which were measured on all 86 sets with 0 failures (see the parent). `T0AbsWeakRes` is the first field restricted to the columns where the drop side fails; `T0NotBumpKid` is the second field unchanged.
- How often the premise holds (`../absorb.py`, 16 sets, at most 3,000 matrices each, 13,048 steps): the drop-side absorption fails at 9 columns (18 instances with `n = 2, 3`), none of them a seed column of `t0-seeds`. In 14 instances `AbsAt M N i` holds and `BadAbsShape` holds too; in 2 `AbsAt` holds and `UpgAbsShape` holds; in 2 `AbsAt` fails and `BadAbsShape` holds. `NotBumpKidXU` has 2 instances, both hold.
- In most instances the failing summand is below `W_N(i)`, so the window of `AbsAt` is empty: `AbsAt` holds although the drop side fails.
- On all 86 sets `AbsAt M N i` fails at `t = 0` in 2 instances (a 39-column and a 38-column matrix, `n = 2`; `tmp/codex/inv3v3_inputs_full_20261101.jsonl`). In both the failing column `i` is two levels above `g = P_0(r)`: its bump child is the parent of `g`. Smallest matrix where the drop side fails (37 columns): `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,1)(11,2,0)(9,2,1)(10,2,1)(11,1,0)(12,1,0)(12,0,0)(13,1,1)(14,1,1)(10,2,0)(11,3,1)(12,3,1)(13,1,0)(14,1,0)(15,0,0)`, `i = 32`.
- What the drop inputs give at such a column: the field `ab` of `HDropInputsV3` (`BumpAbsCB2`, with `v(x) = 0` at `t = 0`) has two alternatives, the drop-side absorption or the weak route of `PV2` at `i` (`WkVA`, `WCSP2`, `CntX`). So where the drop side fails, the weak route holds; `CntX` then says that `i` has no counted child in `M` (the other alternatives of `CntX` need `i = x − 1` or `x` a child of `i`, impossible for `i < r`). This is one field of both shapes. The other fields of the shapes are not derived.
- Not examined: why the shapes hold at these columns, and whether `NotBumpKidXU` is structural.
