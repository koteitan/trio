[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# pair-before-copies

at a step of type `t = 1` with `P_0(x) ≠ P_1(x)`, for a sibling pair of `M[n]` before the copies, `v_N(w) ≤ v_M(w)` (`StepMonoSib1N`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

At a step (`StepCtx3 M ρ rk`) whose last column `x` has type `t = 1` and `P_0(x) ≠ P_1(x)` (the case `q ≠ r` of `t = 1`), let `n ≥ 2` and `σ` be a valuation of `N = M[n]` with `Inv3V3`. Let `u < w` be children of `p` in `N` with the hypotheses of `SibColU4` in `N`: no child of `p` between them, `col u = col w ≠ bump N p`, not both counted, `w` has a bump child that has a child, and not (`w − 1` upgrades to `w` and `u` is topped). If `w < x`, then `σ.v w ≤ ρ.v w`.

Proved from the residual `HQNInputsV3` (the inputs of the engine of this case): `stepMonoSib1N_of_qn` (`V3ASibMonoN.lean`). The proof gives the statement for every column: for every `i < x`, `σ.v i ≤ ρ.v i` (`stepMonoV3_t1_qn`).

Lean: `stepMonoSib1N_of_qn`, `stepMonoV3_t1_qn`, `stepMono_t1_qn`, `t1_chainBm`, `stepMonoV3_t1` (`V3ASibMonoN.lean`); `StepMonoSib1N`, `stepMonoSib1_of_N`, `stepMonoV3_t1_qr` (`V3ASibMono1.lean`); `StepMonoSib1`, `stepMonoSibV3_of_1` (`V3ASibMono0.lean`); `StepMonoSibV3`, `StepMonoV3`, `sib_before_copies` (`V3ASibStep.lean`)

## Tree

No children.

Depends on (not a child): [t1-qn-inputs](../../../expand-t1-keeps-inv/t1-qn-inputs/README.md)

## Points

- Type: order preservation at one step, relative to a column. `N` and `M` have the same columns before `x`, and `N` is smaller at `x`; the claim is that the value `v` of a column before `x` does not grow.
- Use: `sib_before_copies`. For a pair `(u, w)` of `N` with `w < x`, the pair is a pair of `M`, and `v_N(u) = v_M(u)` unless the pair is in the inflation case. With `v_N(w) ≤ v_M(w)` the comparison of `M` passes to `N`.
- How it is proved. The engine of this case is an induction on `n` (`WfQnA8.t1_chainB`). In its step the valuation `σ` of `N = M[n]` is known at every column `g < x`, in three regions:
  - `g` off the dependency set `DepX M x false`: `σ.v g = ρ.v g` (`hE.2`, `glueZ_v_lt`). The chain returns this.
  - `g` in the dependency set and off the closure of the bad calls `B n`: `σ.v g = fsD (ρ.v g) ζ` with `ζ = gamS μ b_r seed (n − 2)` (`hE.2`, `glueZ_v_dep`), and `fsD (ρ.v g) ζ < ρ.v g` because `ρ.v g` has a hole (`hHole`, `hok_of_holeT`).
  - `g` in the closure: `σ.v g ◁ ρ.v g` (`WfQnA3.engine_t1B`), so `σ.v g < ρ.v g`.
  The chain used the second and third only for `Good3` and the root. `V3ASibMonoN.lean` repeats `WfQnA8.t1_chainB`, `WfQnA9.t1_mainB`, `WfQnA10.t1_main2B`, `WfQnA11.t1_main_structB`, `WfQnA12.t1_main_dropG2B`, `WfQnA18.t1_main_vlocSX3` and `V3Main.qn_carrierV3` with the conjunct `∀ g < x, ρN.v g ≤ ρ.v g` kept (the copies were made by a script; the proofs are the same except for 9 added lines in the chain). The valuation of `N` is unique (`agree_of_cons`), so the statement holds for every valuation with `Cons` and `Rk`.
- No new hypothesis was needed: the hypotheses are those of `qn_carrierV3`, which are the fields of `QnInputsV3`.
- The statement for every column and every type of the last column is the sibling lemma `step-mono`. For an arbitrary invariant the use of this lemma is `KW.sib_before_copies` (`V3ASibKW.lean`), with step monotonicity as a hypothesis (`KW.StepMonoV3S`).
- The same statement in the other cases, for every `i < x`.
  - `t = 2` (`stepMonoV3_t2`, `V3ASibMono2.lean`): the engine has the fact before the comparison of the roots (`hoff`: off the dependency set the values are equal; `hdl`: on the set, `σ < ρ`, for `o` and for `v`) and keeps only the roots; `t2_assembleRootXU`, its three callers and `t2_rootV3U` were repeated with the other conclusion.
  - `t = 0` (`stepMonoV3_t0`, `V3ASibMono0.lean`): the values of `N` are explicit (`t0_vals`), and `T0DFU0` gives `σ < ρ` at the `v`-calls of the dependency set.
  - `t = 1`, `P_0(x) = P_1(x)` (`stepMonoV3_t1_qr`, `V3ASibMono1.lean`): `QRStepChain.qr_chainV3f_step` returns "for `g < x` off `DepX M x false`, `v_N(g) = v_M(g)`", and the residual interface `QrLocStepV3` gives `DQC η true (ρ.v i) (σ.v i) tS` on the set (`DQC.toDQ`, `DQ.lt`). `qr_carrier_stepV3` was repeated with the other conclusion.
- Measured (`../route.py`, `../route_cap3000.log`, `../resid_route.py`, `../resid_route_cap3000.log`: the 79 sets other than the 7 large ones, at most 3,000 matrices of each, `n = 2, 3`): at `t = 1`, 180,306 steps with `v_N(i) ≤ v_M(i)` for every `i < x`; 2,268 pairs with the hypotheses of this lemma at `t = 1` (both cases of `q`), `v_N(w) < v_M(w)` in 1,080 and equal in 1,188. No failure.
- The 2,268 pairs by case (`../t1_pairs.py`, `../t1_pairs_cap3000.log`, the same sets and cap; 69,137 matrices with `P_0(x) ≠ P_1(x)` and 21,016 with `P_0(x) = P_1(x)`). `P_0(x) ≠ P_1(x)`: 1,664 pairs; `r < w < x` 1,580 (equal 878, smaller 702), `w < r` 84 (equal 26, smaller 58). `P_0(x) = P_1(x)`: 604 pairs; `r < w < x` 256 (all equal), `w < r` 348 (equal 28, smaller 320). So in both cases the value of `w` does decrease in a part of the pairs, and "the pair keeps its values" is false as a route.
