[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# pair-before-copies

at a step of type `t = 1` with `P_0(x) ≠ P_1(x)`, for a sibling pair of `M[n]` before the copies, `v_N(w) ≤ v_M(w)` (`StepMonoSib1N`)

Status: 🚨 open

## Lemma

At a step (`StepCtx3 M ρ rk`) whose last column `x` has type `t = 1` and `P_0(x) ≠ P_1(x)` (the case `q ≠ r` of `t = 1`), let `n ≥ 2` and `σ` be a valuation of `N = M[n]` with `Inv3V3`. Let `u < w` be children of `p` in `N` with the hypotheses of `SibColU4` in `N`: no child of `p` between them, `col u = col w ≠ bump N p`, not both counted, `w` has a bump child that has a child, and not (`w − 1` upgrades to `w` and `u` is topped). If `w < x`, then `σ.v w ≤ ρ.v w`.

It follows from the statement for every column: for every `i < x`, `σ.v i ≤ ρ.v i` (`StepMonoV3`).

Lean: `StepMonoSib1N`, `stepMonoSib1_of_N`, `stepMonoV3_t1_qr` (`V3ASibMono1.lean`); `StepMonoSib1`, `stepMonoSibV3_of_1` (`V3ASibMono0.lean`); `StepMonoSibV3`, `StepMonoV3`, `sib_before_copies` (`V3ASibStep.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Type: order preservation at one step, relative to a column. `N` and `M` have the same columns before `x`, and `N` is smaller at `x`; the claim is that the value `v` of a column before `x` does not grow.
- Use: `sib_before_copies`. For a pair `(u, w)` of `N` with `w < x`, the pair is a pair of `M`, and `v_N(u) = v_M(u)` unless the pair is in the inflation case; these two facts are proved. With `v_N(w) ≤ v_M(w)` the comparison of `M` passes to `N`. This is the only open statement below `sibling-v-le`.
- The same statement is proved, for every `i < x`, in the other cases.
  - `t = 2` (`stepMonoV3_t2`, `V3ASibMono2.lean`): the engine has the fact before the comparison of the roots (`hoff`: off the dependency set the values are equal; `hdl`: on the set, `σ < ρ`, for `o` and for `v`) and keeps only the roots; `t2_assembleRootXU`, its three callers and `t2_rootV3U` were repeated with the other conclusion (by a script: the proofs are the same up to the last step).
  - `t = 0` (`stepMonoV3_t0`, `V3ASibMono0.lean`): the values of `N` are explicit (`t0_vals`), and `T0DFU0` gives `σ < ρ` at the `v`-calls of the dependency set.
  - `t = 1`, `P_0(x) = P_1(x)` (`stepMonoV3_t1_qr`, `V3ASibMono1.lean`): `QRStepChain.qr_chainV3f_step` returns "for `g < x` off `DepX M x false`, `v_N(g) = v_M(g)`", and the residual interface `QrLocStepV3` gives `DQC η true (ρ.v i) (σ.v i) tS` on the set (`DQC.toDQ`, `DQ.lt`). `qr_carrier_stepV3` was repeated with the other conclusion.
- Material for the open case (`qn_carrierV3`, `V3QNCarrierV3.lean`), read in the source and not used.
  - The calls go `qn_carrierV3` → `WfQnA18.t1_main_vlocSX3` → `WfQnA12.t1_main_dropG2B` → `WfQnA11.t1_main_structB` → `WfQnA10.t1_main2B` → `WfQnA9.t1_mainB` → `WfQnA8.t1_chainB`. `t1_chainB` and `t1_mainB` return, with the valuation of `N`, "for `g < x` off `DepX M x false`, `v_N(g) = v_M(g)`"; `t1_main2B` drops it. Repeating the four wrappers with this conjunct kept would give the equality off the dependency set.
  - On the dependency set nothing is returned. Inside the chain the valuation of `N` equals the glued valuation `glueZ M x ρ (shiftV ρP L) (fun _ => gamS μ br seed (n − 2))` off the closure of the bad set `B n` (`E1_M`, `WfQnL5.lean`; the hypotheses of `ResT1B` and `StepT1B`, `WfQnA8.lean`): there a `v`-call of the dependency set has the value `fsD (ρ.v i) ζ`. On the bad set, the first field of `ResT1B` gives `Lhd z (σ.v i) (ρ.v i)`. That `fsD (ρ.v i) ζ ≤ ρ.v i` at these calls (`hok` in `t1_main_vlocSX3`: `fsD t ζ < t` for the terms with a hole) and the closure of the bad set were not followed.
- Measured (`../route.py`, `../route_cap3000.log`, `../resid_route.py`, `../resid_route_cap3000.log`: the 79 sets other than the 7 large ones, at most 3,000 matrices of each, `n = 2, 3`): at `t = 1`, 180,306 steps with `v_N(i) ≤ v_M(i)` for every `i < x`; 2,268 pairs with the hypotheses of this lemma at `t = 1` (both cases of `q`), `v_N(w) < v_M(w)` in 1,080 and equal in 1,188. No failure.
