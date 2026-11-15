[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# vra-qn-dom

case qn: the components of `s′ = v_N(q)` at the levels of `r` (`T2VRAQNDom`)

Status: ⬜ open

## Lemma

Case qn (`CL M r = Lc ++ [q]`, `q ≠ r`). Let `V = v(r)`, `B = t2B V ρ Lc`, `s′ = qnS M ρ r L q`. For every level `u` of `r` in `M` (`LevAt M ρ r u`) with `¬ V < u` and every component `g` of `s′` at `u`:

`g ≤ Ω_{s′}`, or `g ≤ B`, or `g ≤ d` for a component `d` of `V` at `u`.

Lean: `T2VRAQNDom` (`V3T2VRASeed.lean`), `LevAt` (`V3T2VRA.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Measured with 0 failures on the 86 sets. Not proved.
- It is the part of the seed frame of qn needed for `VSmallRAll`. With `../../t2-seed-frames/qn-dom-f` it gives `T2SeedQNDom`.
