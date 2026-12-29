[← Back](../README.md) | [Chinese (Simplified)](Rank-zh-Hans.md) | [Chinese (Traditional)](Rank-zh-Hant.md) | [English](Rank.md) | [Japanese](Rank-ja.md) | [Korean](Rank-ko.md)

# Investigating the inverse via three-row BMS ranks

[Bounding the order type](Width.md) | [Basic rank preservation proof](../../../rank.md) | [Converter](../../README.md) | [Lean examples](RankExamples.lean)

## Results and scope

Let `w` be the least infinite ordinal and put `W_a = psi_a(0)`.

| Domain | Results proved in Lean |
|---|---|
| All standard matrices below SRO | Rank uniqueness, range of ranks and decomposition as a sum over roots |
| All countable standard terms up to `psi_0(W_w + psi_1(w))` | Inverse of Ytosk evaluation, cofinality, rank preservation and termination of the Lean search from SRO |
| All countable standard terms | Theorem `probe_iff` in [Criterion.lean](Criterion.lean) proves a criterion equivalent to the global claim. Proving the criterion everywhere remains open at this stage |

## Computing rank from smaller matrices

In [Rank.lean](Rank.lean), `BMRank.rank` is the rank of the BM4 expansion relation.
Zero copies are allowed. Agreement with the original three-row BMS rank of googology-lean follows from
`bm4_rank` in [Inverse.lean](../Inverse.lean).

```text
B([]) = 0
B(M)  = sup_n (B(M[n]) + 1)    (M nonempty)
```

A root is a column with first entry 0. For a matrix A with one root,
define its index I using all lexicographically smaller standard matrices D with one root.

```text
I(A) = sup { I(D) + 1 | D < A }
B(A) = w ^ I(A)
```

These are `index_eq` and `principal_bms`. For example, `(000)` has index 0 and rank 1.
Appending `(100)` to A increases the index by one and multiplies the rank on the right by w,
because the expansions concatenate n copies of A.

With several roots, split the matrix at its roots into pieces A1, ..., Ar from left to right. Then

```text
B(M) = w ^ I(A1) + ... + w ^ I(Ar)
I(A1) >= ... >= I(Ar)
```

by `cnf`. Conversely `assemble` shows that concatenating in this order gives a standard matrix.
The sum is ordinal addition, so order matters. None of this uses conjectures about Ytosk evaluation.

## When rank alone determines the corresponding object

In [Common.lean](Common.lean), `H = height` denotes the BMS rank of the SRO matrix itself and
`L = ceiling` denotes `Ord.psi Lam 0` from googology-lean.

- Standard matrix ranks take every ordinal from 0 up to but excluding H exactly once (`matrices`).
- Countable standard terms denote every ordinal from 0 up to but excluding L exactly once (`terms`).

Thus if `Term.val(a) < H`, exactly one matrix has the same rank as a.
`Common.atRank` selects it noncomputably.
`Common.convert` returns the empty matrix outside the domain. The rank preservation theorem assumes the range condition above.
The counterexample to surjectivity in `Common.goals` takes all three-row matrices as codomain, including nonstandard ones.

The condition that Ytosk evaluation recovers the term from the matrix for every pair of equal rank
is called `Agreement`. It implies `L <= H` (`lower`).
Indeed, direct expansions of SRO have known values forming a sequence of terms cofinal in L.
If H were below L, we could choose such a term with value at least H.
The corresponding matrix has rank below H, so another term of that rank would also be its value. This contradicts uniqueness of evaluation.

The global statement `Forest.Complete` is equivalent to the conjunction of `Agreement` and `H <= L`.
Equality of H and L alone does not establish agreement with the specified Ytosk evaluation.

## Proved interval and search

[Powers.lean](Powers.lean) uses `(110)` followed by k copies of `(200)`.
For the prefix `(000)(111)` the following correspondence is proved for every natural k.

```text
psi_0(W_w + psi_1(k))  <->  (000)(111)(110)(200)^k
psi_0(W_w + psi_1(w))  <->  (000)(111)(110)(200)(300)
```

Powers on the right denote column repetition. Expansion of the second matrix with k copies gives the first.
`Powers.segment.run?` runs through the upper endpoint. For inputs in the interval its result agrees with the standard matrix
of the same rank (`run_iff_rank`). A counterexample to single-step preservation and commutation by reindexing
is the pair `(000)(111)` and `(000)(100)`.

In [Search.lean](Search.lean), `checked` checks the 14 steps from SRO to this upper endpoint.
At every step it verifies that all candidates with fewer copies fall in the proved interval.
By `agrees`, for each input through the endpoint the Lean `search` result stabilizes at sufficiently large budgets.
The Python version checks one column at a time and follows a different procedure from the formalized Lean search.

## Reducing the remaining condition to finite computations

In [Criterion.lean](Criterion.lean), `probe_iff` proves that the following statement is equivalent to the global claim.

For a countable standard term a above the endpoint suppose `search` returns M at some budget.
For arbitrary natural j,n, some i and budget l satisfy all three conditions below.

1. `i < l` and `a[j] <= a[i]` for the fundamental sequence of the term.
2. `search a[i] l` returns a matrix C.
3. `M[n] <= C` in lexicographic order.

For fixed l, `probe a M j n l` checks the conditions. Existence of l is a statement over infinitely many inputs.

Sufficiency follows from two arguments.

- Above any term there is a term with successful search (`Search.marker`). Repeatedly choose a smaller successful term at or above the target. Well-foundedness forces the process to reach the target (`total`).
- Every expansion of a matrix is bounded by the matrix of a smaller successful term, so matrix rank is at most term value (`upper`). Conversely, at a first output with rank too small, a smaller term already uses the matrix of that rank. This contradicts uniqueness of evaluation (`lower`).

Theorem `complete_of_indices` in [Limit.lean](Limit.lean) gives another sufficient condition.
It suffices there to treat one-root matrices above `Series.summit` containing no `(100)` and not ending in `(110)`.
This induction simultaneously proves standardness of the root argument.

## Cofinality immediately below SRO

[Markers.lean](Markers.lean) proves evaluation formulas for every copy count at each direct expansion of SRO.
Put `A[k] = SRO[k+1]` and write `W^r(x)` for r iterations of `x -> W_x`.
The brackets in `A[k]` index the matrix. The second brackets in `A[k][n]` denote expansion.

```text
F(k,x) = psi_0(W^(k+1)(x))
t(k,0) = w^2
t(k,n+1) = F(k,t(k,n))

evaluate(A[k])    = psi_0(W^(k+2)(1))
evaluate(A[k][0]) = 0
evaluate(A[k][n]) = t(k,n)                  (n >= 1)
```

`t(k,0)` is the initial value of the recurrence. The matrix for zero copies is empty.
`Markers.direct_step` proves strict descent of the value under every expansion.
By `cofinal_step` any standard term below the original value can be exceeded by expansions at arbitrarily large copy counts.
By `all_hits`, for positive copy counts Lean search on this term recovers the expanded matrix.
Thus `Criterion.Test` holds at each `A[k]` (`all_pass`).
This alone does not establish rank preservation at all matrices below `A[k]`.

## Separating the two directions

In [Directions.lean](Directions.lean), `Hit(a,A)` means that the Lean `search`
returns A on input a with some finite budget. The two statements below may use different witness terms.

- **Output side**. Given `Hit(a,A)` with nonempty A, for every expansion `A[n]`,
  there exists `Hit(c,C)` such that `c < a` and `A[n] <= C`. This is equivalent to `Desc3` (`outputs_iff`).
- **Input side**. Given `Hit(a,A)`, for every `b < a`
  there exists `Hit(c,C)` with `b <= c < a`. This is equivalent to existence of a finite budget for every input (`inputs_iff`).
  Under `Desc3` it is also equivalent to `EvalCof` (`cof_iff`).

The output side alone ensures that every standard matrix is the output of some successful term and that `B(A) <= Term.val(a)`.
Together these conditions imply global rank preservation (`independent`).
Both are proved up to `psi_0(W_w + psi_1(w))` and at the matrices `A[k]` immediately below SRO.
A uniform proof for the remaining successful searches is still needed here (`output_iff` and `input_iff`).
