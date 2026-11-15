[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-kids

case C2: the values of the counted children of `r` in `M[n]` (`C2Kids6`)

Status: 🚨 open

## Lemma

Case C2, `n ≥ 2`, `σ` a valuation of `N = M[n]` with `Good3`, `CL M r = Lc0 ++ [c0]`, and not the shape `C2Len1 M q c0`:

1. if `c0 − 1` upgrades to `c0`, then `o_N(d) = o_M(d)` for every `d ∈ Lc0`,
2. if `c0` has a counted child in `M` and `o_N(c0) = ψ_s(y)` with `y ≠ 0`, then `o_M(c0) = ψ_s(yM)` with `y ≤ yM`.

Lean: `C2Kids6`, `T2C2Kids6` (`V3C2Kids6.lean`), `C2Len1` (`V3C2Shape2.lean`), `depS_C2_gen`

## Tree

No children. This lemma is a leaf.

## Points

- Field 1 is proved when `c0 − 1` does not upgrade to `c0` (`depS_C2_gen`: a bound on the dependency closure that does not use the shape). Only the upgrade case remains.
- Field 2 concerns four frames with a path of length 2 (`c0 → w1 → q − 1`). It is the switch of the trigger at `c0`: the same core as `../t2-seed-frames/qr-no-switch`.
- Measured with 0 failures on the 86 sets. Not proved.
