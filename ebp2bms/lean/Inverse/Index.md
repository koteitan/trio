[← Back](../README.md) | [Chinese (Simplified)](Index-zh-Hans.md) | [Chinese (Traditional)](Index-zh-Hant.md) | [English](Index.md) | [Japanese](Index-ja.md) | [Korean](Index-ko.md)

# Extending the googology-lean conversion to all fundamental sequence terms

[Partition at subscript omega+1](OmegaPartition.md) | [Bound on all expansions](Shield.md) | [One more step through A(w+1)](OmegaBundle.md) | [Rank proof](../../../rank.md) | [Prefix search](Locate.md) | [Interval of known ranks](Fan.md)

Write `W_b = psi_b(0)` and `A(b) = psi_0(W_b)`. The subscript b is a standard term from 0 up to but excluding epsilon_0.

The [original map](https://github.com/koteitan/googology-lean/blob/main/Googology/Goals/TrioReach.lean) accepts A(b). For successor subscripts the fundamental sequence leaves the domain, giving a counterexample to cofinality restricted to the original domain.

The function `Ytosk.Inverse.Index.Extension.convert?` in [IndexExtension.lean](IndexExtension.lean) converts A(b) and all its fundamental sequence terms. Denote it by f. It takes a Term from googology-lean and returns an Option Mat, with none outside the domain. The theorems domain_iff and convert_iff establish this domain.

| Input | Output of f |
|---|---|
| Natural number n | n copies of (000) |
| A(0) = omega | (000)(100) |
| A(b), b > 0 | Same matrix as the original exbToTrio |
| Fundamental sequence term n of A(b+1) | towerMatrix b n |

We corrected the original output only for A(0). The original empty matrix has value 0 and cannot represent omega. By [val_iff](IndexGoals.lean) and [run_iff](IndexTrace.lean) the original output is correct exactly when b > 0.

## Proved properties

- By [convert_val](IndexExtension.lean), a successful output is standard and Ytosk's Val equals the input.
- By [reach and compare_rank](IndexOrder.lean), for every pair of convertible terms the conversion preserves and reflects both reachability by a positive finite number of expansions and rank comparisons.
- By [input and cofinal_at](IndexCofinal.lean), every A(b) satisfies the following conditions.

```text
If A(b) -> c, then f(A(b)) ->+ f(c)
If f(A(b)) -> M, some c satisfies A(b) -> c and f(c) ->* M
```

The arrows denote expansions in exbOT and bmsAllL 2 from googology-lean. The signs + and * denote one or more and zero or more steps, respectively. From these conditions rank_at proves one induction step for rank preservation without global Desc3 or EvalCof.

## Successor subscripts

Put `T(b,n) = psi_0(psi_b^(n+1)(0))`, term n of the fundamental sequence of A(b+1).
Let D(n) be expansion n of f(A(b+1)). Here n starts at 0, corresponding to n+1 copies in Ytosk's convention.

| b | Matrix order |
|---|---|
| 0 | f(T(0,n)) = D(n+1) |
| Successor | f(T(b,n)) = D(n) |
| Positive limit | f(T(b,n)) < D(n) < f(T(b,n+1)) |

For positive limits D(n) ends in a horizontal sequence of columns. Append another copy of the last additive unit of A(b) without its first column to obtain f(T(b,n+1)). By [IndexReplay.lean](IndexReplay.lean) this duplication is realizable by BM4 expansion.

For example, b = omega gives the following order.

```text
f(T(b,0))   (000)(111)
D(0)        (000)(111)(210)
f(T(b,1))   (000)(111)(210)(111)
D(1)        (000)(111)(210)(310)
```

[IndexPair.lean](IndexPair.lean) shows that the copied marker column determines the terminal subscript without being counted twice in the parent sum. The theorem [tower_val](IndexTwin.lean) proves recovery of the input for all b and n. By [tower_cofinal](IndexTower.lean), for every D(k) there are arbitrarily large n such that f(T(b,n)) reaches D(k).

For every positive subscript, [interleave and value_eq](IndexLocal.lean) show that the Ytosk values of the original matrix expansions and the fundamental sequence are mutually cofinal, and the input rank equals the supremum of the successors of these expansion values. Agreement of matrix ranks with Ytosk values after expansion requires a separate proof.

## Range of rank agreement

In [IndexRank.lean](IndexRank.lean), below proves rank agreement and successful prefix search for all convertible terms through T(omega,1), including every tower with a finite subscript.

By reduction, rank preservation over the domain of f is equivalent to rank preservation for the following two families.

- T(omega,n) for n >= 2
- T(b,n) for omega < b < epsilon_0 and n >= 1

For n = 0 we have A(b) itself. The theorem trioSource_rank_reduction in googology-lean reduces the original positive subscript case to successor subscripts above omega. Apply [tower_rank](IndexTower.lean) there. If ranks agree at arbitrarily high towers, they also agree at their supremum A(b+1).

The two families and the totality of [prefix search](Locate.md) for arbitrary countable standard terms remain open at this stage.

## Fundamental sequences of towers with subscript omega

By [omega_segment](OmegaDomain.lean), on all inputs in the domain of f through A(omega+1), prefix search returns the same matrix as f. For each input the search also succeeds both for every fundamental sequence term and for every matrix expansion. This is [Closed](LocateClosed.lean), which includes the reachability and cofinality conditions above.

Consider T(omega,n+1) in detail. Write U(x) = psi_omega(x). Term k of its fundamental sequence is psi_0(U^(n+1)(W_k)). On the matrix side, the indices shift by one.

| Operation on T(omega,2) | Matrix | Fundamental sequence index |
|---|---|---|
| Before expansion | (000)(111)(210)(310)(111) | |
| Image of term 0 by prefix search | (000)(111)(210)(300) | 0 |
| Expansion 0 in bmsAllL 2 | (000)(111)(210)(310) | 1 |
| Expansion 1 in bmsAllL 2 | (000)(111)(210)(310)(110)(221)(320)(420) | 2 |

- [expand_top](OmegaTower.lean) shows that expansion copies the block of n+1 horizontal columns, increasing the first two rows by one each time.
- By [eval_step](OmegaRead.lean) and [match_step](OmegaSteps.lean), with k+1 copies the final copy has subscript k+1 and the whole value equals fundamental sequence term k+1. The theorem [no_match](OmegaSteps.lean) proves disagreement with term k.
- By [first_hit](OmegaHit.lean), replacing the final column (n+2,1,0) of a single copy by (n+2,0,0) yields term 0. Thus [child](OmegaClosed.lean) gives the matrix of each fundamental sequence term for every natural k.
- [bound](OmegaPrefix.lean) shows that every prefix partway through copying has a smaller value than the completed matrix. By this bound [positive and closed](OmegaClosed.lean) guarantee the remaining searches.

By [rank_at](OmegaSteps.lean), if for fixed n matrix rank and value agree for arbitrarily many copies, ranks agree at T(omega,n+1). If such n are unbounded, successor_rank gives agreement at A(omega+1). The rank assumption for the copied matrices remains unproved here.

## Expanding once more

Let S be fundamental sequence term k+1 of T(omega,n+2), for arbitrary natural numbers n,k. Write C(j) for the image of fundamental sequence term j of S, and D(j) for expansion j of the image of S in bmsAllL 2.

[second and middle](OmegaWindow.lean) prove the following.

- C(0) is the image of fundamental sequence term k of T(omega,n+2).
- C(j+1) appends exactly one column to D(j+1) and is a proper prefix of D(j+2).
- Thus D(j+1) < C(j+1) < D(j+2). The larger matrices reach the smaller ones in finitely many steps.

For example, with n = k = 0 the image of S is (000)(111)(210)(310).

| Matrix | Columns |
|---|---|
| D(0) | (000)(111)(210) |
| D(1) | (000)(111)(210)(300)(411)(510) |
| C(1) | (000)(111)(210)(300)(411)(510)(600) |
| D(2) | (000)(111)(210)(300)(411)(510)(600)(711)(810) |

By [between](OmegaActual.lean) the value of D(j+1) lies between terms j and j+1 of S. By [trail_bound](OmegaTrail.lean) every proper prefix of D(j) has smaller value than D(j). The theorems [second_hit and sub_closed](OmegaSeek.lean) give successful prefix searches for every C(j) and D(j). For D(j) the search input is its Ytosk value.

By [rank_of_cofinal](LocateRank.lean) and [sub_rank](OmegaRank.lean), agreement of matrix rank and value at either C(j+1) or D(j+1) for arbitrarily large j gives agreement at S. The choice may depend on j. Establishing this condition remains for the second-stage rank proof.

## Limits of cofinality on the extended domain

For all b < epsilon_0, [search and convert_run](IndexSearch.lean) show that whenever f returns M, prefix search also returns M with a budget based on its column count. Moreover source_closed covers every fundamental sequence term of A(b) and every expansion of f(A(b)) by prefix search.

When cofinality witnesses must lie in the domain of f, [cofinal_iff and step_closed_iff](IndexGapDomain.lean) give the following three equivalent conditions.

1. The input is a natural number or A(b).
2. Every fundamental sequence term of the input belongs to the domain of f.
3. Cofinality restricted to that domain holds at the input.

The largest term in the domain below T(b,n+1) is T(b,n). But f(T(b,n+1)) can expand in one step to a matrix larger than f(T(b,n)). No witness in the domain reaches that matrix. The theorem escapes gives a fundamental sequence term outside the domain, and misses gives an expansion outside the image. For T(omega,2) above, prefix search handles such terms and matrices.

[checked](IndexChecked.lean) collects these results in the TransGoals format of googology-lean. Injectivity is proved. Counterexamples refute single-step preservation, commutation, surjectivity and cofinality at all points restricted to the domain. Rank equality remains open, with rank_goal_iff reducing it to the two families above.

## Fundamental sequences of towers at successor subscripts

For all b < epsilon_0 and natural numbers n,j, child in [SuccReach.lean](SuccReach.lean) returns the preimage C(j) of fundamental sequence term j of T(b+1,n+1). Let D(j) be expansion j of the image of T(b+1,n+1) in bmsAllL 2, using j+1 copies.

    D(j) < C(j) < D(j+1)

child_val proves agreement with Ytosk's Val, and child_between proves finite reachability on both sides of the preceding formula. Thus one can descend to the image of each fundamental sequence term (child_step). For every expansion D(j), one can also descend to it from C(j) with the same j (child_cofinal). For this cofinality statement we extend the domain beyond f.

### Construction

The [first expansion](SuccContext.lean) D(0) is the image of T(b+1,n). Define H(j) as the prefix of D(j+1) one column longer than D(j).

- For b zero or a successor ordinal, C(j) = H(j). By [simple_hit](SuccTip.lean) prefix search also returns it.
- For b a positive limit ordinal, the value of H(j) is strictly below the target. Theorem [tip_iff](SuccExact.lean) gives the exact condition for the one-column method to work. C(j) appends another copy of the last marker of b to H(j). Theorems [tagged_roots](SuccLimit.lean) and [tagged_standard](SuccReach.lean) justify this construction and its standardness. Recovery of C(j) by prefix search in this case remains open here.

For example, take n = 0 and j = 0.

| b | D(0) | C(0) | D(1) |
|---|---|---|---|
| 0 | (000)(110) | (000)(110)(200) | (000)(110)(200)(310) |
| omega | (000)(111)(210)(320) | (000)(111)(210)(320)(410)(111) | (000)(111)(210)(320)(410)(520) |

Theorem [raw_between](SuccActual.lean) directly compares matrix values and fundamental sequences from googology-lean. By no_match the value of D(i) differs from fundamental sequence term j for all i,j. Every D(j) and H(j) is recovered by prefix search on its value ([copy_hit and tip_hit](SuccInterval.lean)).

### Reduction to rank

Theorem [value_eq](SuccRank.lean) gives the following.

    P(T(b+1,n+1)) = sup_j (value(D(j)) + 1)
    B(f(T(b+1,n+1))) = sup_j (B(D(j)) + 1)

Here value interprets the Ytosk term as an ordinal. Theorem rank_iff equates agreement of the ranks with mutual cofinality of the two sequences on the right. By [rank_two](SuccInterval.lean), rank preservation at A(b+2) for the original conversion follows if, for arbitrarily large n and then arbitrarily large j, rank and value agree at either D(j) or H(j).

## Following fundamental sequences one level further

Write g for `Ytosk.Inverse.Index.NextLayer.convert?` in [NextConvert.lean](NextConvert.lean).
Only the term itself is needed as input. There is no need to identify the source fundamental sequence or its index.

- Where f succeeds, g returns the same matrix (extends_first).
- For any nonzero a in the domain of f, g converts every fundamental sequence term of a, including term 0 (step).
- By [Graph.val and Graph.reach](NextGraph.lean), throughout the domain of g Ytosk's Val agrees with the input, and g preserves and reflects finite reachability. Graph.compare_rank gives the corresponding result for rank comparisons.
- For every a in the domain of f and every expansion of f(a), some g(b) descends to that expansion, with b a fundamental sequence term of a (cofinal_at). The witness b ranges over the domain of g.

Let a = T(b,n+1), let c(i) be its fundamental sequence term i and let D(j) be expansion j of f(a) in bmsAllL 2. D(j) uses j+1 copies.

| b | Conversion by g |
|---|---|
| 0 | Use the previously proved interval to convert all terms below A(1) |
| Successor | [SuccDecode](SuccDecode.lean) recovers the subscript, tower height and fundamental sequence index. For every i, D(i) < g(c(i)) < D(i+1) |
| Last additive unit omega^t with t a positive limit | [BandStep](BandStep.lean) and [BandZero](BandZero.lean) prove success of prefix search for every i |
| Last additive unit omega^(t+1) | By [LinkSteps](LinkSteps.lean), g(c(j+1)) = D(j). [LinkFirst](LinkFirst.lean) computes term 0 and proves f(T(b,n)) < g(c(0)) < D(0) |

[BandCases](BandCases.lean) classifies the limit subscripts.
In [NextDecode](NextDecode.lean), number follows the final exponent of b to recover the fundamental sequence index.
In [NextConvert](NextConvert.lean), convert_iff characterizes successful inputs and outputs by Graph in [NextGraph](NextGraph.lean).
Theorem [both](NextCofinal.lean) gives a corresponding pair bounding any given expansions on both sides.

### Term 0 for a final successor exponent

If b = a + omega^(t+1), term 0 of the fundamental sequence of b equals a.
Of the n+1 columns following the matrix of b, [LinkFirst.matrixAt](LinkFirst.lean) lowers the second entry of the last column by one.
For positive a append another copy of the marker of the last additive unit of a.
Here is an example for n = 0.

| b | g(c(0)) |
|---|---|
| omega | (000)(111)(200) |
| omega + omega | (000)(111)(210)(321)(410)(111) |

### Cofinality within the domain of g

By [accepted_iff](NextDomain.lean) the domain of g consists of all terms below A(1) together with all terms reached by following fundamental sequences zero, one or two times from the original A(b).
For x convertible by g, [cofinal_iff and step_closed_iff](NextBoundary.lean) show the following conditions are equivalent.

- Either x belongs to the domain of f or x is below A(1).
- Every fundamental sequence term of x is convertible by g.
- For every expansion of g(x) there is a fundamental sequence term y of x such that g(y) descends to that expansion.

For any other x, [Point.prev](NextGap.lean) gives the immediate predecessor of x in the domain of g.
By [Point.live](NextLive.lean), g(x) ends in a column other than (000). Hence it has an expansion strictly above the image of that predecessor.
This expansion lies outside the image of g, giving a counterexample for cofinality restricted to its domain.

### Computing rank from expansions

Over the full domain of f, [IndexDescent](IndexDescent.lean) proves standardness of all expansion values including zero copies, strict descent from the parent and weak monotonicity in copy count. For nonempty outputs, the sequence of matrix expansion values and the fundamental sequence of the input are mutually cofinal.

[IndexSup](IndexSup.lean) generalizes the two supremum formulas above to every nonempty f(a).
In [NextRank](NextRank.lean), rank_of_children derives rank preservation at a from preservation at its fundamental sequence terms convertible by g.
rank_of_points assumes rank preservation at the new Points outside the domain of f. By rank_goal_iff in [NextChecked](NextChecked.lean), rank preservation throughout the domain of g is equivalent to rank preservation at Points above [the Fan interval](Fan.md). This remains open here.
In the same file checked collects the proof of injectivity and counterexamples to single-step preservation, commutation, surjectivity and cofinality everywhere within the domain, in the TransGoals format of googology-lean.
