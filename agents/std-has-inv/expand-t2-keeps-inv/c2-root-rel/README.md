[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-root-rel

case C2: the argument of `o(r)` built from all counted children does not grow (`T2C2RootRel4`)

Status: ⬜ open

## Lemma

Case C2, `n ≥ 2`, `σ` a valuation of `N = M[n]` with `Good3`. Let `V = v_M(r)`. Then

`spArg(V, 0, Σ_{c ∈ CL M r} o_N(c))` is equal to, or `◁`, `spArg(V, 0, Σ_{c ∈ CL M r} o_M(c))`.

Lean: `T2C2RootRel4` (`V3CanonBump.lean`), `t2C2RootRel3_of4`

## Tree

No children. This lemma is a leaf.

## Points

- Only the full list `CL M r` is asked. The shorter prefixes lie inside `Lc0`, where `../c2-kids` gives equal values (`t2C2RootRel3_of4`).
- Measured with 0 failures on the 86 sets. Not proved.
