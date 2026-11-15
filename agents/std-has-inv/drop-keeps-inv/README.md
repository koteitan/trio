[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# drop-keeps-inv

the inputs of the drop lemma hold at the last column of every standard matrix (`HDropInputsV3`)

Status: ⬜ open

## Lemma

For every standard `M` (`≠ SRO`, length `≥ 2`) with `Inv3V3 M ρ rk`, the five inputs of the drop lemma hold at the last column `x` (`DropInputsV3 M ρ rk`):

- `hard` (`HardArg`): in a frame of `M.take x` whose last counted child is in the `⊴` relation with the same subscript `s > v(i)`, where the old and the new child both rewrite the state and the high parts differ, the components of the new argument at the level `v(i)` are at most `H s y′`,
- `vst` (`VSmallNew`): the same for a last counted child of `M.take x` whose `v` changes,
- `ws` (`BumpWeakSrcB2`) and `ab` (`BumpAbsCB2`): the strong absorption, or the weak route, at the bump terms,
- `ua`: if `x − 1` upgrades to `k` and `v(k) = v(P_1(x − 1)) + W` with `W ≠ 0`, then every summand `q < W` of `v(P_1(x − 1))` satisfies `q ◁ W`, or the weak condition `WCSP2` holds.

Lean: `HDropInputsV3`, `DropInputsV3`, `dropV3_of_inputs`, `hDropV3_of_inputs` (`V3DropV3.lean`), `HardArg` (`V3DropStrong.lean`), `VSmallNew` (`V3DropMain.lean`), `BumpWeakSrcB2` (`WfSdP2.lean`), `BumpAbsCB2` (`WfSdH4.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- The drop lemma itself is proved (`drop_all_hardW2B`): from these inputs it gives `DropV3 M ρ rk`, the relation between the values of `M.take x` and of `M`. What is open is the five inputs.
- The conclusion `HDropV3` is used in many places: `prefix_inv`, the context `ctx3`, and the lower bounds of the surjectivity side (`hEngPath_of`, `hCntAtG0_of`).
- False forms found earlier: the strong absorption at an upgrade (`UpgAbsX`), and the shape `HDropU`, which fails on expanded matrices of the special family `Bad2`. The present inputs use the weakened conditions (`WCS2`, `BumpAbsCB2`).
- Probe written for an earlier form: `tools/probe_dropres.py`.
- The core of the order side (see `expand-t2-keeps-inv/t2-seed-frames/qr-no-switch`) is also a statement about how the change of the last leaf propagates in a drop.
