[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2-upg

`HCntRoot2` when `x − 1` upgrades to `x`

Status: 🚨 open

## Lemma

Class upg: `x − 1` upgrades to `x`. The base calls are `(v, x − 1)` and `(o, q)` with `q = P_0(x)`: in `N` the column `x` is no longer the target of the upgrade and becomes a counted child of `q`. Claim: the relation holds at both bases, and the calls above them form a chain with unchanged frames; hence `fsD(o_A(Rt), k) ≤ o_N(Rt)`.

Lean: not stated yet

## Tree

No children. This lemma is a leaf.

## Points

- Not started in Lean. 263 measured instances; the bounds at `(v, x − 1)` and `(o, q)` hold in all.
- The successor point is the `ω` of `v(x) = v(P_1(x)) + ω`, which `x − 1` reads through the upgrade.
- Chain shape: as for bump, a shape lemma for the dependency closure of the bases is needed.
- This is the smallest class. Do it last; the lemmas of the other two classes may cover parts of it.
