[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2-cnt

`HCntRoot2` when `x` is a counted child of `q = P_0(x)`

Status: 🚨 open

## Lemma

Class cnt: `x` is a counted child of `q = P_0(x)`. The base call is `(o, q)`. Claim: the relation (`fsD(old, k) ≤ new ≤ old`, strict for `k = 0`) holds at `(o, q)`, and the calls above `(o, q)` form a chain with unchanged frames; hence `fsD(o_A(Rt), k) ≤ o_N(Rt)`.

Lean: not stated yet; shape lemmas `hOS_t1X`, `dv_shapeX` (`V3T2D.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Not started in Lean. 4,311 measured instances; the bounds at `(o, q)` hold in all of them.
- Chain shape: `hOS_t1X` and `dv_shapeX` (with their hypotheses `hXu`, `hXb`) are expected to apply. This has not been checked in Lean.
- Base: the explicit form of `o_N(x)` on the tower of copies (rows 0 and 1 ascend) and the trigger at the frame of `q` are needed. The successor point is the `ω` of `v(x) = v(P_1(x)) + ω`.
- Next step: measure the explicit form of the new argument of `o_N(q)` against the old one, then brute-force a candidate base lemma in the style of `step_lb_succ` before writing Lean.
- This is the largest class and the closest to existing lemmas. Start here.
