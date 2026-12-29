[← Back](../README.md) | [Chinese (Simplified)](Tower-zh-Hans.md) | [Chinese (Traditional)](Tower-zh-Hant.md) | [English](Tower.md) | [Japanese](Tower-ja.md) | [Korean](Tower-ko.md)

# The inverse through psi_0(W_w + W_1)

[Lean proofs](Tower.lean) | [Why the ranks agree](../../../rank.md) | [Previous interval](Lift.md)

Write `L = psi_0(W_w + W_1)` for the upper endpoint and `P = (000)(111)(110)` for the corresponding matrix.
`Tower.segment.convert` is a bijection between countable standard terms up to L and standard three-row matrices up to P in lexicographic order.
We proved cofinality and rank preservation on this interval without additional assumptions. Evaluation uses [Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean).

## Translation rule

Put `F(x) = psi_0(W_w + x)`.
For `x < L` we can construct the matrix of F(x) directly from the translation of x.

1. Replace every column `(a,b,c)` by `(a+1,b,c)`.
2. Prepend `(000)(111)`.

For example, `F(0)` translates to `(000)(111)`, and `F(F(0))` to `(000)(111)(100)(211)`.
The special argument `W_1` gives P. For the argument L itself, `F(L)` is nonstandard and the result is `none`.

```lean
import Inverse.Tower
open Ytosk.Inverse.Tower Googology.Notation.ExBuchholz

#eval run? (wrapTerm (wrapTerm .nil))
-- some [(0, 0, 0), (1, 1, 1), (1, 0, 0), (2, 1, 1)]
#eval run? (wrapTerm Term.tW)
-- some [(0, 0, 0), (1, 1, 1), (1, 1, 0)]
```

`run?` applies this rule recursively and uses the general interval search for the remaining terms.
`run_spec` proves agreement with the general search on every input. The procedure handles sums and returns `none` for nonstandard terms or terms outside the interval.
By `extends_lift`, every successful translation on the earlier interval still gives the same result.

## How the fundamental sequences differ at the same endpoint

Write `F^k(x)` for the result of applying F to x k times. The index n starts at 0.

| System | nth expansion of the upper endpoint |
|---|---|
| Ytosk ψ fundamental sequence | `F^(n+1)(0)` |
| googology-lean ψ fundamental sequence | `F^(n+1)(1)` |
| googology-lean BMS | Expansion of P in BM4 with copy count n+1 |

`peak_fs` and `exb_step` give the two fundamental sequences. By `interleave`, the following holds for each n.

```text
F^(n+1)(0) < F^(n+1)(1) < F^(n+2)(0)
```

Compare one-step expansions of the ψ term and the BMS matrix at the same index in googology-lean.

| n | BMS expansion of P | Translation of the ψ fundamental sequence term for L |
|---|---|---|
| 0 | (000)(111) | (000)(111)(100) |
| 1 | (000)(111)(100)(211) | (000)(111)(100)(211)(200) |
| 2 | (000)(111)(100)(211)(200)(311) | (000)(111)(100)(211)(200)(311)(300) |

**The matrix on the right has exactly one extra column `(n+1,0,0)` at the end** (`converted_step`).
The matrix on the left always has an even number of columns and the one on the right an odd number, so changing the index cannot make them agree (`no_matching_index`).
Expanding the right-hand matrix once more at index 0 removes the last column and gives the matrix on the left (`delete_last`).
This illustrates how cofinality can hold even when one-step preservation fails.

## Proof outline and remaining range

`upgrade` and `inner` show that embedding a three-row argument by the rule above preserves the correspondence of internally referenced columns and their values.
`pack_tree` extends this correspondence to all expansions. If the last column is zero, the proof uses finitely many repetitions of the entire matrix.
Otherwise it uses expansions of the argument. `child` handles each expansion of P, and `segment` includes the endpoint.

`goals` and `goalsAll` give counterexamples to one-step preservation and commutation. For `goalsAll`, whose codomain consists of all three-row matrices, surjectivity also has a counterexample.

`rank_inverse_iff_above` states the remaining necessary and sufficient condition for a rank-preserving inverse to give a bijection on the full range below SRO.
For every standard matrix M below SRO that is lexicographically greater than P and does not end in a zero column, it remains to show that the value v(M) is standard
and that for every natural number k some copy count n satisfies the following inequalities.

```text
n >= k + 2
v(M)[k] <= v(expand M n) < v(M)
```

Here `v(M)[k]` denotes the kth term of Ytosk’s fundamental sequence.
