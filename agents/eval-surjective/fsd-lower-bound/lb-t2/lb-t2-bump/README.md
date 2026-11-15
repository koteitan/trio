[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2-bump

`HCntRoot2` when `x` is the bump child of `q = P_0(x)`

Status: ⬜ open

## Lemma

Class bump: `x` is the bump child of `q = P_0(x)`. The base calls are `(v, q)` and `(o, q)`: in `N` the column `x` becomes a counted child of `q`, so the frame of `(o, q)` changes too. Claim: the relation holds at both bases, and the calls above them form a chain with unchanged frames; hence `fsD(o_A(Rt), k) ≤ o_N(Rt)`.

Lean: not stated yet; `chg_struct` (structure of the changed calls `ChgX`)

## Tree

No children. This lemma is a leaf.

## Points

- Not started in Lean. 1,217 measured instances; the bounds at `(v, q)` and `(o, q)` hold in all.
- The successor point is the `+ 1` inside the bump term `ω^(… + 1)` of `v(q)`. The base lemma for `v` is of the type of `omega_lb_succ`.
- Chain shape: the existing shape lemmas are stated for the calls that reach `o(x)`. Here the dependency closure starts from `(v, q)`, so a shape lemma for the closure of the base is needed. Check whether `chg_struct` gives it.
