[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# pair-before-copies

at a step of type `t = 1`, for a sibling pair of `M[n]` before the copies, `v_N(w) ≤ v_M(w)` (`StepMonoSib1`)

Status: 🚨 open

## Lemma

At a step (`StepCtx3 M ρ rk`) whose last column `x` has type `t = 1`, let `n ≥ 2` and `σ` be a valuation of `N = M[n]` with `Inv3V3`. Let `u < w` be children of `p` in `N` with the hypotheses of `SibColU4` in `N`: no child of `p` between them, `col u = col w ≠ bump N p`, not both counted, `w` has a bump child that has a child, and not (`w − 1` upgrades to `w` and `u` is topped). If `w < x`, then `σ.v w ≤ ρ.v w`.

It follows from the statement for every column: for every `i < x`, `σ.v i ≤ ρ.v i` (`StepMonoV3`, `stepMonoSibV3_of`).

Lean: `StepMonoSib1`, `stepMonoSibV3_of_1` (`V3ASibMono0.lean`); `StepMonoSibV3`, `StepMonoV3`, `sib_before_copies` (`V3ASibStep.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Type: order preservation at one step, relative to a column. `N` and `M` have the same columns before `x`, and `N` is smaller at `x`; the claim is that the value `v` of a column before `x` does not grow.
- Use: `sib_before_copies`. For a pair `(u, w)` of `N` with `w < x`, the pair is a pair of `M`, and `v_N(u) = v_M(u)` unless the pair is in the inflation case; these two facts are proved. With `v_N(w) ≤ v_M(w)` the comparison of `M` passes to `N`.
- The same statement is proved at `t = 2` (`stepMonoV3_t2`, `V3ASibMono2.lean`) and at `t = 0` (`stepMonoV3_t0`, `V3ASibMono0.lean`), for every `i < x`. Method at `t = 2`: the engine has the fact before the comparison of the roots (`hoff`: off the dependency set the values are equal; `hdl`: on the set, `σ < ρ`, for `o` and for `v`) and keeps only the roots; the proofs were repeated with the other conclusion. Method at `t = 0`: the values of `N` are explicit (`t0_vals`), and `T0DFU0` gives `σ < ρ` at the `v`-calls of the dependency set.
- Material for `t = 1`, read in the source and not used yet.
  - Case `q = r` (`qr_carrier_stepV3`, `V3QRStepV3.lean`): `QRStepChain.qr_chainV3f_step` returns, with the valuation of `N`, "for `g < x` off `DepX M x false`, `v_N(g) = v_M(g)`". The residual interface `QrLocStepV3` (a field of `t1-qr-inputs`) gives, for a `v`-call `i < x` of the dependency set, `DQC η true (ρ.v i) (σ.v i) tS`; `DQC.toDQ` and `DQ.lt` give `σ.v i < ρ.v i`. `QrLocStepV3` asks for a valuation `ρP` of `M[n − 1]` with `ρP.o r < ρ.o x` and `ρP.o r ≠ z`; the chain returns these for `n − 1 ≥ 2`, and its base case passes them for `M.take x`.
  - Case `q ≠ r` (`qn_carrierV3`, `V3QNCarrierV3.lean`): `WfQnA18.t1_main_vlocSX3` returns only the comparison of the roots. Its proof was not read further.
- Measured (`../route.py`, `../route_cap3000.log`, the 79 sets other than the 7 large ones, at most 3,000 matrices of each, `n = 2, 3`): at `t = 1`, 180,306 steps with `v_N(i) ≤ v_M(i)` for every `i < x`; 2,268 pairs of this lemma, `v_N(w) < v_M(w)` in 1,080 and equal in 1,188. No failure.
