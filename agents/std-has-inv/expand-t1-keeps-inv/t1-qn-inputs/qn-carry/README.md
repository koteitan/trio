[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-carry

with a bad call at the seed level: the 8 carried fields and the order of the roots at `M[n]` (`carry`, `StepT1Carry`)

Status: 🚨 open

## Lemma

At a step of type `t = 1` with `P_0(x) ≠ r`, assume that some column is a bad call at the seed level `ζ_0`. Let `n ≥ 2`, `B` the set of bad calls at `ζ_{n-2}`, `ρP` a valuation of `M[n-1]` with `Good3` and `Inv3V3`, and `σ` a valuation of `N = M[n]` with `Good3` that agrees with the glue (`glueZ` at `ζ_{n-2}`) at every call outside the closure of `B`. Then `σ` has the 8 fields of `CarryV3` at `N` (`vs`: `VSmallF`, `fc`: `FrameClosed`, `fo`: `FrameOT`, `kd`: `BumpKidsDec`, `td`: `BumpTermDec`, `ph`: `PH3cG`, `fc3`: `FC3`, `vra`: `VSmallRAll`) and `RootP N σ` (the `o` of the roots do not increase from left to right).

Lean: the field `carry` of `QnBadRes7` (`V3AT1QnVlt.lean`) and of `QnBadRes` (`V3AT1QnKids.lean`); `carry_clean` (`V3AT1QnCarry.lean`); `StepT1Carry`, `stepT1B_of_carry` (`V3AT1QnInn.lean`); `CarryV3`, `inv3V3_of_parts` (`WfExQ2.lean`); `RootP` (`V3RootPN.lean`); `WfQnA8.StepT1B`

## Tree

No children. This lemma is a leaf.

## Points

- `StepT1Carry` replaces the field `step` (`StepT1B PnV3`, all 23 fields of `Inv3V3` at `N`); the other 14 fields are discharged in `stepT1B_of_carry` (parent README). This is the same split as `expStepQ_V3` makes for `q = r`.
- Without a bad call at the seed level `StepT1Carry` is proved (`carry_clean`, parent README). What is left is the case with a bad call at the seed level. In the 86 sets such sources occur only in `graftQ1`, `graftQ2`, `graftQ3`.
- Measured (the 86-set audit, at the true valuation of every `M[n]`, `n = 2, 3`, 4,384,740 sources, with and without bad calls): `vs` 304,387,097, `fc` 119,125,990, `fo` 304,387,097, `kd` 65,064,395, `td` 168,381,707, `ph` 12,812,342, `fc3` 48,593,327, `vra` 227,180,790, `rootP` 8,769,480 instances, 0 failures.
- With a bad call the values on the closure are not the glue: at a bad call `i` the true value is `v_N(i) = V_i + A[ζ]` (the window summand is not absorbed any more), and the change goes up through `o(i)`, `o(P_0(i))` and the ancestors. The facts about these values come from the engine on the closure (`ResT1B`, `engine_t1B`: the values drop by `◁`), which is not a hypothesis of the step. No route is known for this case.
- Partial route, not written in Lean: at a level `n` whose own set `B` is empty (possible although the seed level has a bad call, because the window shrinks), `qn_glue` and the seven producers of `carry_clean` that do not need the frame map of `M[n-1]` apply as they are (`fc`, `fo`, `kd`, `td`, `ph`, `fc3`, `rootP`). `vra` and `vs` need `FrameMapT1` and the hole information at `M[n-1]`, where the valuation is not the glue.
- `q = r` has the same 8 fields proved for the `DQ` glue (`WfExQ4`–`WfExQ11`, `expStepQ_V3f`), with the residual `VSFResQ` for `vs`.
