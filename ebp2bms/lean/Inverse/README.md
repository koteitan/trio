[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# Range of proved cofinality for the inverse of Ytosk evaluation

[Global problem](../README.md) | [Interval proof](Cofinal.lean) | [Examples](Examples.lean) | [Multiples of the endpoint](Multiples.lean) | [Remaining condition](Remaining.lean)

Write `H = psi_0(W_w)`. Here `W_w` denotes capital omega with subscript `w`.
For every countable standard term with `0 <= a <= H`, `Interval.convert` computes a result without a user-specified search bound.
It assumes neither `Desc3` nor `EvalCof` and uses the evaluation relation [Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean) unchanged.

By `Interval.image` the image consists of all standard matrices with a zero third row together with the endpoint `(0,0,0)(1,1,1)`.
It includes the empty matrix. For standard matrices, checking the third entry of the second column for zero suffices to recognize the two-row range.
Read a missing column as zero (`std2_test`).

| Property | Map from this interval onto the image above |
|---|---|
| Definition | Computable. See `spec` for equivalence with evaluation |
| Single-step preservation | Counterexample |
| Commutation with expansion | Counterexample |
| Injectivity | `injective` |
| Surjectivity | `onto` |
| Cofinality | `cofinal`, `full_cofinal` |
| Rank preservation | `rank`, `full_rank`, `rank_val` |

`Interval.goals` and `Interval.goalsAll` are instances of `TransGoals` from googology-lean.
The latter uses all matrices in `bmsAllL 2` as codomain, so there is a counterexample to surjectivity.

## Computation

```lean
import Inverse.Cofinal
open Ytosk.Inverse.Interval Googology.Notation.ExBuchholz

#eval run? Term.tw
-- some [(0, 0, 0), (1, 0, 0)]
#eval run? (.cons .nil Term.tW Term.tw)
-- some [(0, 0, 0), (1, 1, 0), (0, 0, 0), (1, 0, 0)]
```

`run?` checks standardness and range, returning `none` for out-of-range or nonstandard inputs.
`run_iff` gives a necessary and sufficient condition for each output.
On this interval the earlier Lean `search` also returns the same answer given sufficient finite budget (`search_iff`).
Termination of Python's prefix search remains a separate question here.

## Two directions of cofinality

- By `eval_cof`, given any standard term `t` below the value of the matrix, some expansion has value at least `t`. This lets us choose the copy count at each step of the inverse.
- By `cofinal`, any one-step expansion of the converted matrix is reachable by converting some one-step expansion of the term and then expanding the resulting matrix finitely many times, possibly zero.

The proof uses the fact that expansions of different lengths at different copy counts have different values.
Hence indexing these values by natural numbers gives unbounded indices (`large_index`).
In contrast, `H[0] = w` requires at least two steps on the matrix side.
For `k >= 1`, the term `H[k]` corresponds to the expansion of the endpoint with `k+1` copies (`high_match`).

## Remaining three-row cases

The value of `P = (0,0,0)(1,1,1)(1,0,0)` is `psi_0(W_w + 1)`.
Expansion with `n` copies has value `H * n`, equal to term `n` of Ytosk's fundamental sequence (`Multiples.exact_fs`).

By `Remaining.full_inverse_iff`, a rank-preserving inverse bijection over the full domain below SRO exists
exactly under the following condition `Bounds`. **The general proof of this condition remains incomplete here.**

Consider standard matrices below SRO of length at least 3 with second column `(1,1,1)` and nonzero final column, excluding `P`.
For each such matrix `M`, its value `v(M)` must be standard and every natural number `k` must admit a copy count `n` satisfying
the formula below, where `v(M)[k]` denotes Ytosk's fundamental sequence.

```text
n >= k + 2
v(M)[k] <= v(expand M n) < v(M)
```

Increasing the copy count makes the old expansion a prefix of the new one.
This and well-founded induction on BM4 yield descent for every copy count.
