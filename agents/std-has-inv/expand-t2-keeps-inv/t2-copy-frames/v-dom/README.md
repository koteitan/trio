[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# v-dom

the components of `V′` are dominated at each copy frame (`VDomU`)

Status: ⬜ open

## Lemma

At a copy frame `(a, Lv)` and a level `u` (as supplied by `T2VRAK`), with `f = shf V V′`: every component `g` of `V′` at `u` satisfies

`g ≤ Ω_{f(a)}`, or `g ≤ sh V V′ (spArg(a, 0, ΣLv))`, or `g ≤ d` for a component `d` of `f(a)` at `u`.

Lean: `VDomU` (`V3T2VRAK3.lean`), `vDomU_false` (`V3VDomUPrefix.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- The statement about terms alone is false, even with the premise that `V` is an initial part of the summands of `V′` (`vDomU_false`; found at term size 8–9, `tmp/claude/vdomu_term.py`).
- So the proof has to use the relation between `V = v_P(r)`, `V′ = v_N(r + L)` and `a = v_P(i)` that comes from the matrix. The initial-part premise holds in 72–74% of the frames.
- Measured with 0 failures on the 86 sets. Not proved.
