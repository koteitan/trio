[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-drop-abs

case C1: the absorption of the drop `M.take x` at the columns of `D` other than `q` (`C1AbsW`)

Status: 🚨 open

## Lemma

Case C1 as in [c1-lev-t](../README.md), `T = M.take x` with any valuation `τ`, `M` with `ρ`. Write `bumpW(i) = ω^(1 + Σ_j bumpTerm(i, j))` (over the children `j` of `i`) for the bump term of `i`, in `T` at `τ` and in `M` at `ρ`. Let `D = DepS M {v(q)}` be the closure of the calls that depend on `v(q)` (rules: an `o` call depends on the `v` call of its column and on the `o` calls of its counted children; a `v` call on the `v` call of its row-1 parent, of its upgrade, and on the `o` calls of the children of its bump children). `C1AbsW`: for every column `i < x` with `i ≠ q`, `v(i)` in `D`, and rows 1 and 2 nonzero, and every summand `s` of `v_M(P_1 i)` (`0` if `i` has no row-1 parent), if `s ≥ ψ_0(2)`, `s ≥ bumpW_T(i)` and `s < bumpW_M(i)`, then `s ◁ bumpW_M(i)` (`AbsAt`).

This is the hypothesis `AbsWN` of the engine `deps_lhd_gen` for the drop `T`, at the columns of `D` other than `q`. The rest is proved in `c1_drop_dep`: at `q`, and off `D`, where the bump terms agree in `T` and `M` (a bump child whose child is in `D` puts `i` into `D` by the rule `vbump`), so the premise is empty. It is an instance of the strong alternative of [bump-abs](../../../../../../drop-keeps-inv/bump-abs/README.md), restricted to case C1.

Lean: `C1AbsW`, `c1_drop_dep` (`V3C1Strong.lean`), `DepS` (`V3DepLhd.lean`), `AbsAt` (`WfAbsWEta.lean`), `AbsWN` (`V3T0D.lean`), `bumpW` (`V3BumpDrop.lean`).

## Tree

No children. This lemma is a leaf.

## Points

- Measured (2026-12-11; `../probe_x1abs.py`, `../x1abs_sets.log`; every C1 matrix of the eleven sets of `../x1z_sets.log`): the premise never holds at a column other than `q`. At the 247,376 columns `i ≠ q` with rows 1 and 2 nonzero and `bumpW_T(i) ≠ bumpW_M(i)`, either every summand of `v_M(P_1 i)` is below `bumpW_T(i)` (in 201,259 of them `v_M(P_1 i) = 0`), or some summand is at least `bumpW_M(i)` (3,381) and none lies in between. At all of them `P_1(i) = P_0(i)`. At `q` the premise holds at 93 columns, and so does the conclusion (proved in Lean: `bumpW_T(q) = ω^S`, `bumpW_M(q) = ω^(S+1)`, and a summand in between is `ω^S ◁ ω^(S+1)`).
- The shape of a column of `D` (`vsh_S`): such a column `i ≠ q` with row 2 nonzero has a last bump child `j`, the last child `k` of `j` is in `D` (as an `o` call), and no other child of a bump child of `i` is. So `bumpW_T(i)` and `bumpW_M(i)` differ only through `o_T(k)` and `o_M(k)`. Measured (`../probe_x1gap.py`, `../x1gap_sets.log`, the eleven sets): `k ≠ q` always, and `i` is a row-0 ancestor of `q` exactly when `k` is (11,556 of the 46,117 columns with `v(P_1 i) ≠ 0`).
- No simple bound gives the gap (`../probe_x1gap.py`). The summands of `v(P_1 i)` at these columns: 5,245 have a nonzero subscript (so they are above both bump terms), 37,520 are below `ω^2`, 12,606 have subscript 0 and are below `bumpW_T(i)`, and 1,125 have subscript 0 and are at least `bumpW_M(i)`. The last kind rules out the bound "a summand of `v(P_1 i)` with subscript 0 is at most `bumpW(i)`" in `T` (which would make the premise force `s = bumpW_T(i)`, and the engine has `bumpW_T(i) ◁ bumpW_M(i)`). Some of them equal `bumpW_M(i)`; others exceed it, so the bound fails in `M` too. In the 31 columns `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,2,0)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(5,1,1)(6,1,1)(3,2,0)(4,3,1)(5,3,1)(6,3,0)(4,3,1)(5,3,1)(6,0,0)(7,1,1)(8,1,1)(9,1,0)(7,1,1)(8,1,1)`, at `i = 23` (`P_1(i) = 19`, `q = 29`): `v(P_1 i) = ψ_0(Ω_{Ω_{ω^2}}) = bumpW_M(i)` and `bumpW_T(i) = ψ_0(Ω_{Ω_ω})`. The summands of `v(P_1 i)` come from the bump terms of earlier columns; the gap says that the drop moves the bump term of `i` down past none of them.
- Why the drop inputs do not give it: the field `ab` of `DropInputsV3` (`BumpAbsCB2`) has a weak alternative (`WkVA`, `WCSP2`, `CntX`), and `CntX` holds at every column without counted children. Every column of `D` whose `v` changes has no counted child (`uncnt_of_depvS`).
