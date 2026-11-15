[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-root-frames

case C2: the frames of `r` in every `M[n]` satisfy the seed properties (`SeedFr QPF`, `SeedFr QVF`)

Status: ⬜ open

## Lemma

Case C2: `P_0(x) = q ≠ r`, `q` is not the last counted child of `r`, and `upg M (x − 1) = some k`. For every `n ≥ 2` and every valuation `σ` of `M[n]` with `Good3`, each frame of the seed column `r` in `M[n]` satisfies `QPF` (the seed property for `PH3cG` and `FC3`) and `QVF` (the seed property for `VSmallF` and `FrameClosed`).

Lean: `SeedFr` (`V3PSeedAllG.lean`), `QPF` (`V3SeedPFAll.lean`), `QVF` (`V3SeedVFAll.lean`); fields `SeedPFResV3R19.C2r`, `SeedVFResV3R21.C2r`

## Tree

No children. This lemma is a leaf.

## Points

- Measured with 0 failures on the 86 sets. Not proved.
- Not examined in the present form. Related: `../../c2-kids` and `../../c2-root-rel` control the values of the counted children of `r` in the same case.
