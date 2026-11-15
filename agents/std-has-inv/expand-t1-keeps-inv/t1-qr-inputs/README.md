[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t1-qr-inputs

the local inputs of `t = 1`, `q = r` (`HQRInputsStepV3`)

Status: ⬜ open

## Lemma

At a step of type `t = 1` with `P_0(x) = r`, the bundle `QrInputsStepV3 M ρ r L d0` holds (`d0 = e0(x) − e0(r)`):

- `ua` (`UAwRA`): the absorption at `x − 1`, as a condition on the components at every level,
- `loc` (`QrLocStepV3`): the local comparisons at the frame of `r`,
- `vsf` (`VSFResQ`): the residual of `VSmallF` at the changed children, at the new values.

Lean: `HQRInputsStepV3`, `QrInputsStepV3`, `QrLocStepV3` (`V3QRStepV3.lean`), `UAwRA` (`WfSdP7.lean`), `VSFResQ` (`WfExQ10.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Measured with 0 failures on the 86 sets. Not proved.
- The field `loc` contains the comparison (`DQC`) that the lower bound of `t = 1` uses as its upper bound at the frame of the parent of the leaf (`hEngPath_of`, `V3LBT1.lean`).
- Not examined field by field in the present form.
