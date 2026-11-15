[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# step-mono

at an expansion step the values before the last column do not grow: `v_N(i) ≤ v_M(i)` for `i < x` (`StepMonoV3`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

At a step (`StepCtx3 M ρ rk`) whose last column `x` is not `(0,0,0)`, let `n ≥ 2` and `σ` be a valuation of `N = M[n]` with `Inv3V3`. Then `σ.v i ≤ ρ.v i` for every `i < x`.

Proved from the residuals of the three engines: `stepMonoV3_all` (`V3ASibMonoAll.lean`), from `HFrameV3`, `T0AbsWU`, `T0SeedsN`, `HQRInputsStepV3`, `HQNInputsV3`, `T2BelowAtV3U2`.

The same statement without `Inv3V3` is `KW.HVMono` (`V3ASibGood.lean`): for a standard `M ≠ SRO` and `n ≥ 1`, with valuations of `M` and of `M[n]` in standard form (`Cons`, `Good3`, `Rk`), `v_{M[n]}(i) ≤ v_M(i)` for every `i < x` (`M[1] = M.take x`). It is not proved; it is the hypothesis of `KW.hSibColV3_of_good_mono` beside `KW.HGood`.

Lean: `StepMonoV3` (`V3ASibStep.lean`); `stepMonoV3_all` (`V3ASibMonoAll.lean`); `stepMonoV3_t0` (`V3ASibMono0.lean`); `stepMonoV3_t1_qr` (`V3ASibMono1.lean`); `stepMonoV3_t1_qn`, `stepMonoV3_t1` (`V3ASibMonoN.lean`); `stepMonoV3_t2` (`V3ASibMono2.lean`); `stepMono_t2_at` (`V3ASibAt2.lean`); `StepMonoV3S`, `stepMonoV3S_of` (`V3ASibEngines.lean`); `K.StepMonoV3S` (`V3ASibK.lean`); `KW.StepMonoV3S`, `KW.HDropK` (`V3ASibKW.lean`); `KW.HVMono`, `KW.hDropK_of_mono`, `KW.stepMonoK_of_mono` (`V3ASibGood.lean`)

## Tree

No children.

Depends on (not a child): [frame-holds](../../../frame-holds/README.md), [t0-absorb](../../../expand-t0-keeps-inv/t0-absorb/README.md), [t0-seeds](../../../expand-t0-keeps-inv/t0-seeds/README.md), [t1-qr-inputs](../../../expand-t1-keeps-inv/t1-qr-inputs/README.md), [t1-qn-inputs](../../../expand-t1-keeps-inv/t1-qn-inputs/README.md), [t2-below](../../t2-below/README.md)

## Points

- Type: order preservation at one step, relative to a column. `N` and `M` have the same columns before `x`, and `N` is smaller at `x`; the claim is that the value `v` of a column before `x` does not grow. The same holds for `o` in the measurements; only `v` is proved and used.
- Use: the sibling comparison at the pairs of `N` before the copies (`sib_before_copies`, see the parent). It is the one statement that the sibling induction needs from the engines beyond their outputs. In the theorem for an arbitrary invariant (`KW.hSibColV3_of_engines`, `V3ASibKW.lean`) it is the hypothesis `KW.StepMonoV3S X`, asked only at the steps where the sibling comparison holds at `M` and at its proper prefixes. The drop lemma enters that theorem only as the same statement for `n = 1` (`KW.HDropK X`: `v_{M.take x}(i) ≤ v_M(i)`), so the sibling induction needs one fact about values: the values before the last column do not grow from `M` to `M[n]`, `n ≥ 1`.
- Why it holds. Each engine compares the valuation of `N` with that of `M` on the dependency set `DepX M x` of the last column: off the set the values are equal, on the set they decrease. Each engine had this fact inside its proof and returned only the comparison of the roots.
  - `t = 2` (`stepMonoV3_t2`): `hoff` (equal off the set) and `hdl` (on the set `σ < ρ`, for `o` and for `v`) in `t2_assembleRootXU`.
  - `t = 0` (`stepMonoV3_t0`): the values of `N` are explicit (`t0_vals`), and `T0DFU0` gives `σ < ρ` at the `v`-calls of the set.
  - `t = 1`, `P_0(x) = P_1(x)` (`stepMonoV3_t1_qr`): the chain returns the equality off the set, and `QrLocStepV3` gives `DQC` on it.
  - `t = 1`, `P_0(x) ≠ P_1(x)` (`stepMonoV3_t1_qn`): three regions inside the induction on `n` (`WfQnA8.t1_chainB`): off the set `σ.v g = ρ.v g`; on the set off the closure of the bad calls `σ.v g = fsD (ρ.v g) ζ < ρ.v g`; on the closure `σ.v g ◁ ρ.v g` (`WfQnA3.engine_t1B`).
- How it was exported: copies of the engine proofs with one more conjunct, made by a script (`V3ASibMono2`: `t2_assembleRootXU`, its three callers, `t2_rootV3U`; `V3ASibMono1`: `qr_carrier_stepV3`; `V3ASibMonoN`: `WfQnA8.t1_chainB` and its six wrappers; `V3ASibMono0` directly). No new hypothesis was needed in any case. When the engines are stated again for a repaired invariant, the conjunct should be kept in their conclusions.
- At one step, from the residual fact of that step: `stepMono_t2_at` (`T2BelowAtV3U2 M ρ`).
- It does not follow from the drop lemma: along the prefixes of `N` and of `M` the drop lemma gives only the common lower bound `v_{M.take x}(i) ≤ v_N(i)` and `v_{M.take x}(i) ≤ v_M(i)`.
- With the present invariant the residuals above cannot all hold together with the other residuals of `translation_order_res30` (see the parent, `V3ASibVacuous.lean`). The statement itself is about the values of standard matrices; it is measured below without reference to `Inv3V3`.
- Measured (`../route.py`, `../route_cap3000.log`: the 79 sets other than the 7 large ones, at most 3,000 matrices of each, `n = 2, 3`; a matrix is counted when the evaluator returns a value for `M`, `M[n − 1]`, `M[n]`): `v_N(i) ≤ v_M(i)` and `o_N(i) ≤ o_M(i)` for every `i < x` at 87,918 steps of type `t = 0`, 180,306 of type `t = 1`, 119,666 of type `t = 2`; 0 failures. At the matrices of agent QN where `Inv3V3` fails (`../qn_check.py`, `../qn_check.log`): 6 steps, 0 failures, and `root(N) < root(K)`.
- Measured for `KW.HVMono`, with `n = 1` (`../stepmono_big.py`; a matrix is counted when the evaluator returns a value). The 79 sets other than the 7 large ones, at most 1,000 matrices of each (`../stepmono_small_cap1000.log`): 68,604 matrices; `n = 1`: `v_{M.take x}(i) ≤ v_M(i)` and the same for `o`, for every `i < x`, at all 68,604; `n = 2, 3`: 135,886 steps (`t = 0` 30,800, `t = 1` 62,832, `t = 2` 42,254) with `v_N(i) ≤ v_M(i)`, `o_N(i) ≤ o_M(i)` and `root(N) < root(M)`; 0 failures. The 7 large sets, 1,500 matrices of each (`../stepmono_big_cap1500.log`): 10,500 matrices at `n = 1`, 20,592 steps at `n = 2, 3` (3,402, 11,958, 5,232); 0 failures. In the same runs every pair of adjacent same-column siblings of the expansions has `v(w) ≤ v(u)`: 890,373 pairs in 135,886 expansions and 104,581 pairs in 20,592 expansions, 0 violations.
