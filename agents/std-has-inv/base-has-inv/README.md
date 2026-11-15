[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# base-has-inv

`SRO[n]` has the invariant

Status: ✅ proved

## Lemma

For every `n` with `SRO[n] ≠ []`, the matrix `SRO[n]` has a valuation with `Inv3V3`.

Lean: `hBaseR` (`V3MainV2.lean`), `Inv3V2.toV3` (`WfExQ1.lean`), the case `M = SRO` in `inv3V3_all`

## Tree

No children. This lemma is a leaf.

## Points

- Proved without hypotheses. Nothing is left to do here.
- The base is stated for the older bundle `Inv3V2` and converted by `Inv3V2.toV3`.
