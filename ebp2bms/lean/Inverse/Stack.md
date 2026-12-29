[← Back](../README.md) | [Chinese (Simplified)](Stack-zh-Hans.md) | [Chinese (Traditional)](Stack-zh-Hant.md) | [English](Stack.md) | [Japanese](Stack-ja.md) | [Korean](Stack-ko.md)

# The inverse through psi_0(W_w + w)

[Proofs and examples](Stack.lean) | [Inverse on an interval](Cut.lean) | [Concatenating matrices](Blocks.lean) | [Previous interval](README.md)

`Ytosk.Inverse.Stack.segment.convert` maps countable standard terms up to `psi_0(W_w + w)`
to standard matrices up to `(000)(111)(100)(200)` in lexicographic order. Both endpoints are included.
`(100)` abbreviates a single column `(1,0,0)`. Evaluation uses [Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean).
Neither `Desc3` nor `EvalCof` is assumed on this interval.

## Usage

```lean
import Inverse.Stack
open Ytosk.Inverse.Stack Googology.Notation.ExBuchholz

#eval segment.run? (.psi .nil (.cons Term.tw .nil Term.tw))
-- some [(0, 0, 0), (1, 1, 1), (1, 0, 0), (2, 0, 0)]
```

`run_iff` characterizes exactly when the result is `some M`.
M must be a standard matrix below SRO at or below the upper endpoint, and its value must equal the input term.
The result is `none` for nonstandard terms and terms outside the interval. No search bound is required.
`extends_interval` and `extends_blocks` guarantee agreement with the results on the earlier intervals.

## Translation properties from googology-lean

| Property | Into the corresponding interval of standard matrices (`goals`) | Into all three-row matrices (`goalsAll`) |
|---|---|---|
| Preservation of one expansion step | Counterexample | Counterexample |
| Commutation with expansion | Counterexample | Counterexample |
| Injectivity | Proved | Proved |
| Surjectivity | Proved | Counterexample. SRO has no preimage |
| Cofinality | Proved | Proved |
| Rank preservation | Proved | Proved |

Cofinality means that any one-step expansion of the translated matrix can be reached by expanding the original term once, translating it,
and expanding the resulting matrix finitely many times, possibly zero.
`psi_0(W_w)[0] = w` is a counterexample to one-step preservation. The shortest path between the corresponding matrices takes two steps.

## Proof through the upper endpoint

Let `L(k)` consist of `(000)(111)` followed by k columns `(100)`.
Write `v` for Ytosk evaluation and `M[n]` for expansion with copy count n.

```text
S = (000)(111)(100)(200)
v(S) = psi_0(W_w + w)
S[n] = L(n)
v(L(k)) = psi_0(W_w + k)
v(L(k+1)[n]) = v(L(k)) * n
```

In the last equation the expansion consists of n copies of `L(k)`. For n = 0 the matrix is empty.
`Tree.join` joins matrices at zero columns and proves descent of values and cofinality for subsequent expansions.
`line_tree` uses this in an induction on k.
`Cut.convert` proceeds by choosing the first expansion whose value is at least the target. Strict descent of values ensures termination.

## Remaining condition for the full range below SRO

By `rank_inverse_iff_above`, the necessary and sufficient condition for a rank-preserving inverse to give a bijection on the full range is
`Above`. Consider any standard matrix M below SRO that is lexicographically greater than S and does not end in a zero column.
It remains to prove that its value is a standard term and that for every natural number k some n satisfies the following inequalities.

```text
n >= k + 2
v(M)[k] <= v(M[n]) < v(M)
```

Here `v(M)[k]` denotes the kth term of the fundamental sequence.
