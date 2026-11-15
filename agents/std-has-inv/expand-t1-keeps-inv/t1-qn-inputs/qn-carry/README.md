[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-carry

the 8 carried fields and the order of the roots at `M[n]` (`carry`, `StepT1Carry`)

Status: 🚨 open

## Lemma

At a step of type `t = 1` with `P_0(x) ≠ r`, let `n ≥ 2`, `B` the set of bad calls at `ζ_{n-2}`, `ρP` a valuation of `M[n-1]` with `Good3` and `Inv3V3`, and `σ` a valuation of `N = M[n]` with `Good3` that agrees with the glue (`glueZ` at `ζ_{n-2}`) at every call outside the closure of `B`. Then `σ` has the 8 fields of `CarryV3` at `N` (`vs`: `VSmallF`, `fc`: `FrameClosed`, `fo`: `FrameOT`, `kd`: `BumpKidsDec`, `td`: `BumpTermDec`, `ph`: `PH3cG`, `fc3`: `FC3`, `vra`: `VSmallRAll`) and `RootP N σ` (the `o` of the roots do not increase from left to right).

Lean: the field `carry` of `QnResV3`, `StepT1Carry`, `stepT1B_of_carry` (`V3AT1QnInn.lean`); `CarryV3`, `inv3V3_of_parts` (`WfExQ2.lean`); `RootP` (`V3RootPN.lean`); `WfQnA8.StepT1B`

## Tree

No children. This lemma is a leaf.

## Points

- It replaces the field `step` (`StepT1B PnV3`, all 23 fields of `Inv3V3` at `N`). The other 14 fields are discharged in `stepT1B_of_carry` (parent README). This is the same split as `expStepQ_V3` makes for `q = r`.
- Measured (the 86-set audit, at the true valuation of every `M[n]`, `n = 2, 3`, 4,384,740 sources): `vs` 304,387,097, `fc` 119,125,990, `fo` 304,387,097, `kd` 65,064,395, `td` 168,381,707, `ph` 12,812,342, `fc3` 48,593,327, `vra` 227,180,790, `rootP` 8,769,480 instances, 0 failures.
- This is the only field of the bundle with content on the matrices without bad calls (all sets except `graftQ1`–`graftQ3`).
- Material for the case without bad calls (then `σ` is `glueZ` at every column). The old producers for `glueZ` take single fields of the invariant of `M`, all of which are fields of `Inv3V3`: `expStep_frameClosed_t1S`, `expStep_frameOT_t1`, `expStep_bumpDec_t1`, `expStep_rootP_t1`, `G.expStep_ph3c_t1S`, `G.expStep_fc3_t1S` (assembled for the old invariant in `expStep_core_inv3V2`, `V3ExpInv2.lean`), and `expStep_frameMapT1` with `vsmallRAll_of_mapT1` (`V3T1VSRAll.lean`). `VSmallF` had a residual there (`expStep_vsmallFS`, `V3ExpT1A.lean`). They are stated for `ExpStepT1At` (`V3Good3N.lean`), whose hypotheses include `o_{M[n-1]}(r) = ζ_{n-2}`, the bounds `fsD(o(c), ζ) ≤ o(c)` on `D`, and the hole data `HoleData`. `StepT1Carry` (as `StepT1B`) does not give these. Route, not tried: prove them separately for the canonical valuations (the valuation of `M[n-1]` is unique by `cons_unique`; `o_{M[n]}(r) = ζ_{n-1}` follows from the agreement with the glue at `r`, which is off the closure by `hrB_of`, and `fsD_here`), then apply the old producers.
- With bad calls the values on the closure are not the glue; the facts about them come from the engine (`ResT1B`), which is not a hypothesis of the step. No route for this case.
- `q = r` has the same 8 fields proved for the `DQ` glue (`WfExQ4`–`WfExQ11`, `expStepQ_V3f`), with the residual `VSFResQ` for `vs`.
