[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# vra-seed-c

case C: the frames of `r` in `M[n]` satisfy the condition of `VSmallRAll` (`T2VRASeedC`)

Status: ⬜ open

## Lemma

Case C (`P_0(x) = q ≠ r`, `q` not the last counted child of `r`), `n ≥ 2`, `σ` a valuation of `N = M[n]` with `Good3`. For every frame of `r` in `N` (`CL N r = Lc ++ c :: R`) and every level `u` of `r` in `N`: `QVRAt (v_N(r)) (Lc.map o_N) (o_N(c)) u`.

Lean: `T2VRASeedC`, `T2SVc0`, `t2VRASeedSVC_of` (`V3T2VRASV.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- The part for the case sv is proved (`t2VRASeedSVC_of`, from `T2SVc0`).
- Measured with 0 failures on the 86 sets. Not proved.
