[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-dom-f

case qn: the components of `s′ = v_N(q)` are dominated (`T2SeedQNDomF`)

Status: 🚨 open

## Lemma

Case qn: `P_0(x) = q ≠ r`, `CL M r = Lc ++ [q]`, `Lc ≠ []`. Let `V = v(r)`, `B = t2B V ρ Lc` (the state before `q`) and `s′ = qnS M ρ r L q` (the new `v` of `q`). For every level `u` with `¬ V < u` and every component `g` of `s′` at `u`:

`g = 0`, or `g ≤ B`, or `g ≤ Ω_{s′}`, or `g ≤ d` for a component `d` of `B` at `u`, or `g ≤ d` for a component `d` of `V` at `u`.

Lean: `T2SeedQNDomF` (`V3QNDomF.lean`), `t2SeedQNDom_ofF`

## Tree

No children. This lemma is a leaf.

## Points

- Measured with 0 failures. Not proved.
- With `../../t2-copy-frames/vra-qn-dom` it gives the full `T2SeedQNDom` (`t2SeedQNDom_ofF`).
- The first field of the older `T2SeedQNDom` was false. The counterexamples appeared only on the `t = 2` extensions of an expanded set, not on the basic sets. Measure any change of this lemma there.
