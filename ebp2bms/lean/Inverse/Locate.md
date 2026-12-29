[← Back](../README.md) | [Chinese (Simplified)](Locate-zh-Hans.md) | [Chinese (Traditional)](Locate-zh-Hant.md) | [English](Locate.md) | [Japanese](Locate-ja.md) | [Korean](Locate-ko.md)

# Scope of the guarantees for inverse conversion

[Rank proof](../../../rank.md) | [Interval of rank agreement](Fan.md) | [Search examples](LocateExamples.lean)

`Locate.run a fuel` expands from SRO, reading one column at a time from the left and comparing the Ytosk value to the input term. If too large, expand that prefix. If too small, read another column. When columns run out, double the copy count. Stopping the search early does not rule out a preimage.

In [LocateTerm.lean](LocateTerm.lean), `Hit a D` means that the search returns D. Given a candidate D with n columns, [LocateBound.lean](LocateBound.lean) gives a decision bound of 2n(n+1)^2 steps. Here n is the output length.

| Assumption | Proved result |
|---|---|
| Standard input and successful search | The output is standard and Ytosk's Val equals the input. Hit.sound |
| Two searches succeed | Reachability is preserved and reflected (Hit.reach), and rank comparisons agree (Hit.compare_rank) |
| Search succeeds for all smaller terms | Term rank <= output rank. [Hit.lower](LocateCover.lean) |
| All smaller matrices are in the image of the search | Output rank <= term rank. [Hit.upper](LocateCover.lean) |

[accepts](LocateMatrix.lean) recognizes exactly the standard matrices other than SRO.
By [descent_iff](LocateCut.lean), successful round trips from the values of all standard matrices are equivalent to descent of Ytosk values, Desc3.
By [total_of_cof](LocateCover.lean), EvalCof alone gives success for every standard term.

## Remaining global problem

By [closed_iff](LocateClosed.lean) the global goal is equivalent to the following statement for every Hit a D.

1. For every fundamental sequence term b of a, some E satisfies Hit b E.
2. For every expansion E of D, some b satisfies Hit b E.

Together these conditions are Closed a D. They imply reachability in multiple steps and cofinality for the actual expansions in googology-lean. Global Closed remains open here.

## Proof for expansions of SRO

Let W_x = psi_x(0) and let F(k,x) apply W to x k+1 times and then wrap the result in psi_0.
Put A(k) = SRO[k+1] and B(k,n) = A(k)[n]. Brackets denote Ytosk expansion, including zero copies.
[marker](LocateMarkers.lean) proves that search succeeds on F(k,W_1), the value of A(k).

[LocateMarkerSteps.lean](LocateMarkerSteps.lean) computes term n of the googology-lean fundamental sequence of F(k,W_1) by iterating F(k,.) on 1 exactly n+1 times. Its preimage I(k,n) satisfies

    B(k,n) < I(k,n) < B(k,n+1)

Here < compares matrix ranks. Thus no choice of indices makes a single fundamental sequence step coincide with a single matrix step. On the matrix side in googology-lean, expansion n is B(k,n+1), between I(k,n) and I(k,n+1). Marker.raw_between proves reachability on both sides and Marker.closed proves both conditions above.
