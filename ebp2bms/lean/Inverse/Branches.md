[← Back](../README.md) | [Chinese (Simplified)](Branches-zh-Hans.md) | [Chinese (Traditional)](Branches-zh-Hant.md) | [English](Branches.md) | [Japanese](Branches-ja.md) | [Korean](Branches-ko.md)

# Inserting matrices under (110) and (211)

[Rank definition](Rank.md) | [Powers and logarithms](Epsilon.md) | [Lean examples](BranchExamples.lean)

## Interval with unconditional proofs of inversion and rank preservation

The function `Low.segment.run?` in [LowCut.lean](LowCut.lean) converts between the following intervals.

| System | Range |
|---|---|
| Extended Buchholz | Countable standard terms from 0 through psi_0(W_w + psi_1(W_1)) |
| Three-row BMS | Standard matrices from the empty matrix through (000)(111)(110)(210) |

Here w is the least infinite ordinal and W_a is psi_a(0). Matrices are ordered lexicographically from the left.
Evaluation uses Ytosk's `Val` and rank uses `Rewrite.rank (bmsAllL_wf 2)` from googology-lean.

- By `Low.run_iff` the inverse returns M exactly when M lies in the interval and evaluates to the input term.
- `Low.rank_val` and `Low.run_iff_rank` give the same correspondence in terms of rank.
- `Low.goals` includes injectivity, surjectivity, cofinality and rank preservation on this interval. Earlier counterexamples apply to single-step preservation and commutation.
- By `Low.agrees` in [LowSearch.lean](LowSearch.lean), the Lean search from SRO also gives the same answer with sufficient budget. `Low.checked` checks the ten expansions leading to the upper endpoint.

None of these results assumes global descent or cofinality. The earlier upper endpoint psi_0(W_w + psi_1(w)) lies inside this interval.

## Construction using (110)

Write shift(d,M) for adding d to the first entry of every column of M. Let P have one root and value psi_0(b).

```text
put(P,M) = P ++ (110) ++ shift(2,M)
V(b,x)   = psi_0(b + psi_1(x))
U(P)     = P ++ (110)(210)
```

[Low.lean](Low.lean) proves that the children of (110) agree with the roots of M in order and their values sum to the value x of M.
Columns of P other than its root acquire no new children, and later columns do not change their subscripts.
Thus when the sum is in normal form and x is sufficiently small, put(P,M) has value V(b,x).

[LowStep.lean](LowStep.lean) and [LowTree.lean](LowTree.lean) use induction on all expansions, splitting into empty, successor and limit cases.

- If M is empty, append (110) directly to P. The rank is the least epsilon number above the rank of P.
- If M ends in (000), let N be M without its final column. Expansion copies (110) and shift(2,N) together.
- Otherwise expansion of M commutes with put. Cofinality of the expansions of M transfers to V(b,x).

[LowLimit.lean](LowLimit.lean) and [LowCut.lean](LowCut.lean) compute the value and expansions of U(P).
The conditions on P are `Graft.Seed P b` and `Low.Large P (Om one)`. We also use standardness of U(P).

```text
evaluate(U(P)) = psi_0(b + psi_1(W_1))
U(P)[0]        = []
U(P)[n+1]      = put(P,U(P)[n])
evaluate(U(P)[n+1]) = fs(evaluate(U(P)),n)
```

This case shifts the index by one. By `Low.attach`, for every standard matrix M below U(P), put(P,M) is standard and satisfies the evaluation formula above.
For P = (000)(111) the examples are as follows.

| x | Matrix for V(W_w,x) |
|---|---|
| 0 | (000)(111)(110) |
| w | (000)(111)(110)(200)(300) |
| eps(0) | (000)(111)(110)(200)(310) |
| psi_0(W_w) | (000)(111)(110)(200)(311) |

## Construction using (211)

```text
A(k)    = SRO[k+1]
stem(k) = SRO[k] ++ (111)
piece(M) = (211) ++ shift(3,M)
pack(k,[M1,...,Mr]) = stem(k) ++ piece(M1) ++ ... ++ piece(Mr)
F(k,x) = psi_0(W_(...W_x...))    W occurs k+1 times
```

The theorem `chain_iff` in [Construction.lean](Construction.lean) characterizes when pack is a standard matrix below A(k).
Each M must be standard, all must be at most A(k)[n] for some common n, and they must form a nonincreasing list. Equal consecutive matrices are allowed. These conditions are also sufficient. The proof uses matrix expansion alone.

The evaluation formulas in [Groups.lean](Groups.lean) and [Terminal.lean](Terminal.lean) assume that each M has a verified evaluation including its expansions, with value x below that of A(k).

```text
t = 1 + w^x1 + ... + w^xr
evaluate(pack(k,[M1,...,Mr])) = F(k,w^t)
```

In `Groups.all_correct` the induction hypothesis for all smaller matrices identifies this value with the rank for nonempty lists.
At this stage the induction is still open over the full domain.

[Spiral.lean](Spiral.lean) treats appending another empty matrix. For m > 0 the expanded value is F(k,w^t * m), the m-th fundamental sequence term.
[Stem.lean](Stem.lean) treats the empty list. For k > 0 expanding stem(k) with m positive copies gives value F(k,m).

## Remaining cases in the global proof

In the reduction through `complete_of_late` in [Gates.lean](Gates.lean), the prefix P is SRO[k] or pack(k,L).
[Sibling.lean](Sibling.lean) proves standardness of the required short extensions, and [LowRange.lean](LowRange.lean) handles the interval above P through U(P).
The following columns appear in the remaining cases. Q denotes the remaining sequence.

- P ++ (110)(210) ++ Q with Q nonempty
- P ++ (110)(220) ++ Q or P ++ (110)(221) ++ Q
- P is a pack and its immediate successor column is (111), (200) or (210)

These conditions are necessary. Arbitrary concatenations of these columns need not be standard.
