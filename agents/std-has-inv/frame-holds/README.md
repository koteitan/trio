[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# frame-holds

the frame fields of the last column and the leaf conditions hold at every standard matrix (`HFrameV3`)

Status: 🚨 open

## Lemma

For every standard `N` (`≠ SRO`, `≠ []`) and every `σ`, `rk` with `Cons N σ`, `Rk N rk`, `Good3 N σ`:

- `FrameV3 N σ rk`: the frame fields of the last column,
- `TP1LeafG N σ`: the condition on the limit leaves of a cut (`s < fsD(k, η)`),
- `TP1WLeafG N σ`: there is no successor leaf, and the condition on the limit leaves.

Lean: `HFrameV3`, `FrameV3` (`WfExQ2.lean`), `TP1LeafG`, `TP1WLeafG` (`V3TP1CutG.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- The statement is over all standard matrices. It is not tied to one step of the induction: the drop step and all three expansion steps use it (`ctx3`, `expOut1_of_step_inputs`).
- It is the new form of the earlier residuals `HFrameV2` (ten frame fields of the last column) and `HLeafV2`. Probes written for the earlier forms: `tools/probe_hframe.py`, `tools/probe_frame7.py`, `tools/probe_leafg.py`.
- Not examined in the present form. Next step (not started): measure the present form field by field, and separate the fields that follow from `Inv3V3` of `N` itself from the fields that need the history of `N`.
