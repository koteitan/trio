[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# expand-t1-keeps-inv

the expansion of type `t = 1` keeps the invariant and lowers the value

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

Let the last column be `(a,b,0)` with `b ≠ 0` (`t = 1`, `r = P_1(x)`), and `n ≥ 2`. Then `N = M[n]` (row 0 of the copies ascends by `e0(x) − e0(r)`) has `Inv3V3`, and `eval(N) < eval(M)`.

Proved by `expOut1_of_step_inputs` from the two inputs below, the frame lemma, and the drop lemma (through the step context `StepCtx3`).

Lean: `ExpOutV3 1`, `expOut1_of_step_inputs` (`V3QRStepV3.lean`), `qr_engineDQ2` (`WfQrL16.lean`), `t1_core`, `shift_step` (`WfCofH2.lean`), `true_glue_eq` (`WfQrL18.lean`)

## Tree

- 🚨 [t1-qr-inputs](t1-qr-inputs/README.md) — the local inputs of `t = 1`, `q = r` (`HQRInputsStepV3`)
- 🟡 [t1-qn-inputs](t1-qn-inputs/README.md) — the local inputs of `t = 1`, `q ≠ r` (`HQNInputsV3`)

Depends on (not a child): [frame-holds](../frame-holds/README.md), [drop-keeps-inv](../drop-keeps-inv/README.md)

## Points

- The case split is on `q = P_0(x)`: `q = r` or `q ≠ r`.
- `M[n]` is treated as the previous expansion with the leaf replaced: `o_{M[n]}(x) = o_{M[n−1]}(r)` (`true_glue_eq`, `shift_step`), and the leaf is `o_M(x) = Ω_{v(r)+1}` (`o_last_t1`).
- The engines carry a relation along the calls that depend on `o(x)` (`DepX`), by induction on the rank; the shape lemmas are `hOS_t1`, `dv_shape`.
- The strong absorption for `q = r`, `L = 1` (`T1UpgQRV2`) is false and was removed.
