[← Back](../README.md) | [Chinese (Simplified)](Lift-zh-Hans.md) | [Chinese (Traditional)](Lift-zh-Hant.md) | [English](Lift.md) | [Japanese](Lift-ja.md) | [Korean](Lift-ko.md)

# Inverse through psi_0(W_w + psi_0(W_w))

[Conversion and proof](Lift.lean) | [Properties shared by the intervals](Interface.lean) | [Previous interval](Stack.md)

Put `H = psi_0(W_w)`. The map `Ytosk.Inverse.Lift.segment.convert` is
a bijection between countable standard terms up to `psi_0(W_w + H)` and standard matrices lexicographically at most `(000)(111)(100)(211)`.
This includes the upper endpoint and the empty matrix. We use [Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean) unchanged.

## Conversion rule

Suppose `x <= H`, with M corresponding to x.
The matrix for `psi_0(W_w + x)` is obtained by adding 1 to every entry of the first row of M and prepending the two columns `(000)(111)` (`run_wrap`).

| x | M | Matrix for psi_0(W_w + x) |
|---|---|---|
| 0 | Empty | (000)(111) |
| w | (000)(100) | (000)(111)(100)(200) |
| psi_0(W_1) | (000)(110) | (000)(111)(100)(210) |
| H | (000)(111) | (000)(111)(100)(211) |

```lean
import Inverse.Lift
open Ytosk.Inverse.Lift Googology.Notation.ExBuchholz

#eval segment.run? (.psi .nil (.cons Term.tw .nil (.psi .nil Term.tW)))
-- some [(0, 0, 0), (1, 1, 1), (1, 0, 0), (2, 1, 0)]
```

`run?` handles all standard terms in this interval, including sums. It returns `none` for nonstandard terms and terms outside the interval.
`extends_stack` proves agreement with the previous interval.

## BMS rank

The [rank in googology-lean](https://github.com/koteitan/googology-lean/blob/main/Googology/Rank.lean) is an ordinal determined by the ranks of all one-step expansions.
In [three-row BMS](https://github.com/koteitan/googology-lean/blob/main/Googology/Trans/BMS/common/AllL.lean) the empty matrix is terminal.

```text
rank([]) = 0
rank(M)  = sup { rank(M[n]) + 1 | n = 0, 1, 2, ... }   (M nonempty)
```

Here `M[n]` means expansion at index n of `bmsAllL 2`, using n+1 copies in Ytosk's BM4.
BM4 also allows zero copies. Theorem [bm4_rank](../Inverse.lean) proves equality of the two ranks.

- For all standard matrices below SRO, `Cut.rank_injective` shows that equal ranks imply equal matrices.
- For a countable standard term a and a standard matrix M below SRO, `Lift.run_iff_rank` gives the following equivalence whenever at least one lies in this interval.

```text
segment.run? a = some M  <=>  rank(M) = Term.val(a)
```

When both lie outside the interval, the left side is always false, so we make no such claim.

## Cofinality and remaining problem

`goals` proves injectivity, surjectivity, cofinality and rank preservation without further hypotheses.
[The earlier counterexamples](../README.md) refute single-step preservation and commutation with expansion.
With all three-row matrices as codomain, `goalsAll` also has a counterexample to surjectivity.

`rank_inverse_iff_above` gives a necessary and sufficient condition for a rank-preserving inverse bijection throughout the domain below SRO.
Consider standard matrices M below SRO, lexicographically above this endpoint and with a nonzero final column.
It remains to show that v(M) is standard and for every natural k some copy count n satisfies

```text
n >= k + 2
v(M)[k] <= v(expand M n) < v(M)
```
