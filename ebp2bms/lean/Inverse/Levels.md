[← Back](../README.md) | [Chinese (Simplified)](Levels-zh-Hans.md) | [Chinese (Traditional)](Levels-zh-Hant.md) | [English](Levels.md) | [Japanese](Levels-ja.md) | [Korean](Levels-ko.md)

# Nested finite subscripts and rank preservation

[First branch](Branches.md) | [Rank definition](../../../rank.md) | [Lean examples](RidgeExamples.lean)

Write W_a = psi_a(0), let w be the least infinite ordinal and set P = (000)(111).
Vary the last argument x and write V(x) = psi_0(W_w + psi_1(x)).

## Intervals with proved inverses

| Upper endpoint | Matrix | Inverse |
|---|---|---|
| V(W_1) | P (110)(210) | [Low.segment](LowCut.lean) |
| V(W_2) | P (110)(220) | [Woods.segment](WoodCut.lean) |
| V(W_3) | P (110)(220)(330) | [Levels.segment](LevelCut.lean) |

For each row we prove a bijection onto standard matrices, cofinality and rank preservation on the whole interval from 0 through the endpoint.
Injectivity uses uniqueness of Ytosk evaluation. Surjectivity and rank preservation use descent and cofinality below each point.
Matrix rank is the rank in bmsAllL 2 from googology-lean. We assume neither global Desc3 nor EvalCof.
There are [counterexamples](../README.md) to single-step preservation and commutation.

Using Levels.run_iff and Levels.run_iff_rank in [LevelCut.lean](LevelCut.lean),
we can characterize segment.run? returning M within the interval by either evaluation or rank.
By Levels.search_iff the search from SRO also returns the same matrix with finite budget.
Outside the interval, none from segment.run? gives no information about existence of a correspondence there.

## Reading a term from a matrix

[Woods.lean](Woods.lean) treats subscript 1 and [Levels.lean](Levels.lean) treats arbitrary positive finite subscripts.
Generate Word(d,M,t) by the following rules. The operation shift increases the first entry of each column by d.

- If evaluation is proved correct for A and all its expansions and A has value x, then Word(d,shift(d,A),x).
- If Word(d+1,L,x) and Word(d,R,y) hold and i > 0, then Word(d,(d,i,0) ++ L ++ R,psi_i(x) + y).

The theorem read in [LevelPath.lean](LevelPath.lean) reads this group of columns within a larger matrix.
The first-row parent determines the range of children. The second-row parent has a value exactly one lower.
Thus the subscript is i where the third entry is 0 and no upgrade occurs.

By correct in [LevelResolve.lean](LevelResolve.lean),
if Word(1,M,t) holds and both P ++ M and psi_0(W_w + t) are standard, then P ++ M evaluates to that term and has the rank it denotes.
The general statement allows any P satisfying Graft.Seed.
In [LevelRange.lean](LevelRange.lean), exhaust shows that the same rules represent any standard one-root matrix above P and at most a matrix of this form.

## Copy starting point and fundamental sequences

In [LevelSpan.lean](LevelSpan.lean), when the last column is (d,r+2,0),
let C run from the second-row parent (k,r+1,0) to just before the last column, and let B precede C.
Denote the part of the term corresponding to C by H, a unary expression with the tail as variable.

- Expansion with n copies appends n copies of C to B. Copy j, starting at j = 0, adds j*(d-k) to the first entry.
- Each copy applies H once. Span.iterate shows that n copies represent H^n(0).
- By Span.diagonal, term n of the fundamental sequence of H(W_(r+2)) is H^(n+1)(0).
  The outer expression preserves this fundamental sequence. Zero copies give a smaller matrix than one copy, so cofinality starting at one copy suffices.

## When normalization is needed

Reading P (110)(220)(330) directly gives a subterm psi_1(psi_2(W_3)).
This subterm is nonstandard, and Ytosk's sf reduces it to psi_1(W_3).
Theorems not_ot and normal in [LevelNormal.lean](LevelNormal.lean) check both facts.
At this point the index shift vanishes. The expansion value at n equals fundamental sequence term n of V(W_3), even at n = 0.

In [Staircase.lean](Staircase.lean), erase and flight_read
extend the removal of these extra subscripts to arbitrary lengths.
[Ridge.lean](Ridge.lean) and [RidgePath.lean](RidgePath.lean) prove the following.

```text
Q       = P (110)(221)
eval(Q) = V(W_w)
Q[n]    = P (110)(220)...(n,n,0)
eval(Q[n]) = V(W_n) = fs(V(W_w),n)   (n >= 2)
```

Q[0] is P and Q[1] is P (110). The value decreases for every n and the expansions are cofinal.
Search from SRO reaches both Q and Q[n]. Ridge.pass proves Criterion.Test at Q.
Rank preservation at Q also requires proofs on the intervals below these expansions.

For general prefixes, complete_of_later in [LevelGaps.lean](LevelGaps.lean) reduces the remaining cases to
intervals through staircases of length at least 4, branches starting with (110)(221) and the columns (111), (200) or (210) immediately after pack.
