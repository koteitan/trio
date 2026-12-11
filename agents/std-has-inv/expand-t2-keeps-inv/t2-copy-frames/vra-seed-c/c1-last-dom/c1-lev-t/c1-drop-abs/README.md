[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-drop-abs

case C1: the absorption of the drop `M.take x` at the columns other than `q` (`C1AbsW`)

Status: 🚨 open

## Lemma

Case C1 as in [c1-lev-t](../README.md), `T = M.take x` with any valuation `τ`, `M` with `ρ`. Write `bumpW(i) = ω^(1 + Σ_j bumpTerm(i, j))` (over the children `j` of `i`) for the bump term of `i`, in `T` at `τ` and in `M` at `ρ`. `C1AbsW`: for every column `i < x` with `i ≠ q` and rows 1 and 2 nonzero, and every summand `s` of `v_M(P_1 i)` (`0` if `i` has no row-1 parent), if `s ≥ ψ_0(2)`, `s ≥ bumpW_T(i)` and `s < bumpW_M(i)`, then `s ◁ bumpW_M(i)` (`AbsAt`).

This is the hypothesis `AbsWN` of the engine `deps_lhd_gen` for the drop `T`, at the columns other than `q`; at `q` it is proved (`c1_drop_dep`). It is an instance of the strong alternative of [bump-abs](../../../../../../drop-keeps-inv/bump-abs/README.md), restricted to case C1.

Lean: `C1AbsW` (`V3C1Strong.lean`), `AbsAt` (`WfAbsWEta.lean`), `AbsWN` (`V3T0D.lean`), `bumpW` (`V3BumpDrop.lean`).

## Tree

No children. This lemma is a leaf.

## Points

- Measured (2026-12-11; `../probe_x1abs.py`, `../x1abs_sets.log`; every C1 matrix of the eleven sets of `../x1z_sets.log`): the premise never holds at a column other than `q`. At the 247,376 columns `i ≠ q` with rows 1 and 2 nonzero and `bumpW_T(i) ≠ bumpW_M(i)`, either every summand of `v_M(P_1 i)` is below `bumpW_T(i)` (in 201,259 of them `v_M(P_1 i) = 0`), or some summand is at least `bumpW_M(i)` (3,381) and none lies in between. At all of them `P_1(i) = P_0(i)`. At `q` the premise holds at 93 columns, and so does the conclusion (proved in Lean: `bumpW_T(q) = ω^S`, `bumpW_M(q) = ω^(S+1)`, and a summand in between is `ω^S ◁ ω^(S+1)`).
- Where it matters: at a column `i` off `D = DepS M {v(q)}` the bump terms are the same in `T` and `M` (a bump child whose child is in `D` puts `i` into `D` by the rule `vbump`), so the premise is empty there. This is an argument, not in Lean. So only the columns of `D` with rows 1 and 2 nonzero count; by `vsh_S` such a column has a last bump child `j`, and the bump term of `j` changes only through the last child of `j`.
- Why the drop inputs do not give it: the field `ab` of `DropInputsV3` (`BumpAbsCB2`) has a weak alternative (`WkVA`, `WCSP2`, `CntX`), and `CntX` holds at every column without counted children. Every column of `D` whose `v` changes has no counted child (`uncnt_of_depvS`).
