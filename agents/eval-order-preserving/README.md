[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# eval-order-preserving

`B < A` implies `eval(B) < eval(A)`

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

For standard `A ≠ SRO` and standard `B ≠ []` with `B < A` (the lexicographic order of matrices, `TRIO.seqlex B A`): `eval(A)` and `eval(B)` are in standard form and `eval(B) < eval(A)`.

`translation_order_res30` proves this from the 17 order residuals.

Lean: `translation_order_res30` (`V3KAG2Prefix.lean`), `order_pres`, `reach_of_seqlex` (`V3Order.lean`), `Desc3` (`V3Top.lean`)

## Tree

No children. This lemma is a leaf.

Depends on (not a child): [std-has-inv](../std-has-inv/README.md)

## Points

- This lemma has no open part of its own. Every open hypothesis is a leaf of `../std-has-inv`.
- Chain of the proof: the induction of `../std-has-inv` gives `Desc3` (`eval(M)` is in standard form and `eval(M[n]) < eval(M)`); `reach_of_seqlex` shows that `B < A` implies that `B` is reached from `A` by expansion steps; `order_pres` combines the two.
- The order on terms is the lexicographic order `lt` on standard-form terms; it is well-founded (`wf_OT`, proved).
