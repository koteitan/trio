[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# absorbed-at-base

the components of the summands of `V′` that are absorbed at the base of the descent are dominated (`VDomUR`)

Status: 🚨 open

## Lemma

At a copy frame `(a, Lv)` and a level `u` (as supplied by `T2VRAK`): let `a*` be the base of the descent from `a` (while the head of `a − V` has a subscript `s₀ > V`, replace `a` by `s₀`), and `h = ψ_s(y)` the head of `a* − V` (so `s ≤ V`). For every summand `q` of `V′` with

- `q < h` (`q` is absorbed in `f(a*) = V′ + (a* − V)`),
- `u < s`,
- not (`s = V` and `q` is a summand of `V`),

every component `g` of `q` at `u` satisfies `g ≤ Ω_{f(a)}`, or `g ≤ sh V V′ (spArg(a, 0, ΣLv))`, or `g ≤ d` for a component `d` of `f(a)` at `u`.

The three conditions on `q` are `AbsBase V V′ u a* q`. The conclusion is the conclusion of `VDomU`, at `a`.

Lean: `VDomUR`, `AbsBase`, `desc` (`V3ACpVVDom.lean`, namespace `Ytosk.ACpV`). In the form of the top theorem: `T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomUR V V' a Lv u) M)`.

## Tree

No children. This lemma is a leaf.

## Points

- It gives `VDomU` (`../README.md`, `t2VRAK_VDomU_of_R`), and `VDomU` gives it (`vDomUR_of_vDomU`): it is `VDomU` restricted to the components of the summands with `AbsBase`. It is not proved.
- False for terms alone: the form with the conclusion at `a*` fails in 12,252 of 1,568,303 random tuples of standard terms of size ≤ 8 (`../term_rec.py`, `../term_rec_rnd8.log`). The proof needs the matrix.
- Two kinds of instances, by the subscript `s` of the head `h` of `a* − V`:
  - `s = V`: then `q` is not a summand of `V`. With `V′ = add V W` (`../README.md`) it is `q = W`, the last summand of `V′`, absorbed by a summand `ψ_V(y)`. For `W = 1` the only component is `0`. So this kind needs the upgrade case `W = last(v_N(q₀))`, `q₀ = P_0(x)`. Example with a nonzero component: the matrix printed by `../one.py` in `../show_ante.py`'s first hit (`r = 25`, `i = 26`, `W = ω`, component `1`).
  - `s < V`: `h` is a summand with a subscript strictly between `u` and `V`, and `q < h`.
- What the matrix would have to give: `h` is the summand that a column on the row-1 chain from `r` to `i` (or a column reached by the descent) adds to `V`; `u` is a path level, the `v` of a row-0 ancestor of `i` with rewriting frames down to `i`.
- Measured (`../probe5.py`, `../probe6.py`; 15 and 12 sets, 1,500 and 2,500 matrices each): the instances of `AbsBase` occur (3,053 in the second sample), and there every component of `q` at `u` is `0`. Instances with a nonzero component exist and are rare.
- Measurement on the 86 sets: see `../README.md`.
