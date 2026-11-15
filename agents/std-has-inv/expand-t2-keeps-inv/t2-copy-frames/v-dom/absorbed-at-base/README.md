[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# absorbed-at-base

at the base of the descent, the components of the absorbed summands of `V′` are dominated (`VDomUR`)

Status: 🚨 open

## Lemma

At a copy frame `(a, Lv)` and a level `u` (as supplied by `T2VRAK`): let `a*` be the base of the descent from `a` (while the head of `a − V` has a subscript `s₀ > V`, replace `a` by `s₀`), and `h = ψ_s(y)` the head of `a* − V` (so `s ≤ V`). For every summand `q` of `V′` with

- `q < h` (`q` is absorbed in `f(a*) = V′ + (a* − V)`),
- `u < s`,
- not (`s = V` and `q` is a summand of `V`),

every component `g` of `q` at `u` satisfies `g ≤ Ω_{f(a*)}`, or `g ≤ sh V V′ (spArg(a, 0, ΣLv))`, or `g ≤ d` for a component `d` of `f(a*)` at `u`.

Lean: `VDomUR`, `desc` (`V3ACpVVDom.lean`, namespace `Ytosk.ACpV`). In the form of the top theorem: `T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomUR V V' a Lv u) M)`.

## Tree

No children. This lemma is a leaf.

## Points

- It gives `VDomU` (`../README.md`, `t2VRAK_VDomU_of_R`). It is not proved.
- False for terms alone: it fails in 12,252 of 1,568,303 random tuples of standard terms of size ≤ 8 (`../term_rec.py`, `../term_rec_rnd8.log`). The proof needs the matrix.
- What the matrix would have to give: `h` is a summand that some column on the row-1 chain from `r` to `i` (or a column reached by the descent) adds to `V`, with a subscript `s` strictly between `u` and `V`, and it absorbs a summand `q` of `V′ = add V W`. `u` is a path level: the `v` of a row-0 ancestor of `i` with rewriting frames down to `i`.
- Measured so far (`../probe5.py`, 15 sets, 1,500 matrices each, 50,890 frames): the antecedent occurs, and in every instance all components of `q` at `u` are `0`. A stronger form "the antecedent implies that `comps u q` has no nonzero element" is a candidate; it is not needed for the reduction.
- Measurement of the exact Lean form: `../measure_res.py`; results below when the run is finished.
