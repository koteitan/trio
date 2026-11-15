[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# kag-prefix

the components of `a` and of `s − V` are dominated at each copy frame (`KAG2P`)

Status: ⬜ open

## Lemma

At a copy frame `(a, Lv, cv)` and a level `u` (as supplied by `T2VRAK`), with `f = shf V V′`:

1. outside the initial-part case (the case where `V`, `V′`, `a`, `u`, `f(a)` are in standard form, `u ≤ V ≤ a`, `V < V′` and `V′ = V + W`): every component `d` of `a` at `u` satisfies `d ≤ Ω_{f(a)}` or `d ≤ d′` for a component `d′` of `f(a)` at `u`,
2. if `cv = ψ_s(y)` and `V < s`: every `g ∈ compsAN V u n (s − V)` satisfies `g ≤ Ω_s`, or `g ≤ spArg(a, 0, ΣLv)`, or `g ≤ d` for some `d ∈ compsAN V u m (a − V)`.

Lean: `KAG2P`, `kag2_first_of_prefix`, `kAG2_of_P` (`V3KAG2Prefix.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Field 1 in the initial-part case is proved (`kag2_first_of_prefix`). Outside that case the statement about terms alone is false (term size 8–9; `tmp/claude/kag2_term.py`, `kag2_prefix.py`), so the relation between `V`, `V′` and `a` from the matrix is needed, as in `../v-dom`.
- Measured with 0 failures on the 86 sets. Not proved.
