[← Back](../README.md) | [Chinese (Simplified)](Vault-zh-Hans.md) | [Chinese (Traditional)](Vault-zh-Hant.md) | [English](Vault.md) | [Japanese](Vault-ja.md) | [Korean](Vault-ko.md)

# Rank preservation through Q 220 320 and the remaining conditions for the full range

[Previous interval](Crown.md) | [Rank and inverse translation](VaultRiseCut.lean) | [Remaining conditions for the full range](VaultIsolate.lean)

Three digits represent one column. We order standard matrices lexicographically.

    Q = 000 111 210 210 110 221 320 300 411 510 510
    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    V(x) = psi_0(A + psi_1(B + x))

| Matrix | Ytosk value |
|---|---|
| Q 210 321 310 420 530 (previous interval) | V(psi_1(W_w + psi_1(W_3))) |
| Q 220 | V(W_2) |
| Q 220 310 300 | V(psi_2(W_1 + 1)) |
| Q 220 310 410 | V(psi_2(psi_1(W_1))) |
| Q 220 310 420 530 | V(psi_2(psi_1(W_3))) |
| Q 220 310 421 | V(psi_2(psi_1(W_w))) |
| Q 220 310 421 520 500 611 710 710 | V(psi_2(psi_1(B))) |
| Q 220 310 421 520 500 611 710 710 420 | V(psi_2(psi_1(B + W_2))) |
| Q 220 320 | V(psi_2(W_2)) |

The ranks agree for **all standard matrices** up to and including the last row. The namespace of [VaultRiseCut](VaultRiseCut.lean) is Ytosk.Inverse.Vault.Replay.Rise.

- rank_all proves rank preservation, onto shows that prefix search reaches every matrix, and exact shows that search from SRO returns a matrix of the correct rank.
- locate_iff_rank relates successful prefix search to equality of ranks. cofinal establishes cofinality on this interval.
- Index.Strip.rise_partition raises the lower bound of [First](OmegaPartition.md) to the new endpoint.

## Results for all heights

    R = 110 221 320 300 411 510 510 220 320
    D(k) = SRO[k+1] followed by R
    t(0) = 1
    t(i+1) = W_(t(i))

By [eval and unbounded_both](VaultRise.lean), the value of D(k) is V(W_2) with the outer A replaced by t(k+2). D(k) and its value are cofinal in their respective domains. Given any matrix and term, one k suffices to exceed both.

[exact_start and exact_all](VaultMatch.lean) prove the following when M is Q 220 320 or any D(k).

    evaluate(M[i]) = evaluate(M)[n]  <=>  i = n+1

Reading the copies after expansion gives iterates of J(x) = psi_1(B + psi_2(x)). [advance](VaultAdvance.lean) also handles nested occurrences of this structure within copies.

Rank preservation below SRO[k+1] suffices for rank preservation through D(k). This is [no_first_failure](VaultRise.lean). At this stage we have not derived rank preservation for all intervening matrices from the evaluation formula on the cofinal sequence alone.

## Reading groups of 211 columns at height 0

Start P with 000 111 and append any finite number of pairs consisting of 211 and a matrix. Increase the first component of each column in each matrix by 3. Assume that the list L of matrices paired with their values x satisfies Groups.Placed 0 L and that the entire matrix being evaluated is standard.

    s = w^(1 + w^x_1 + ... + w^x_r)
    H(x) = psi_0(psi_s(x))

| Matrix M | Value | Necessary and sufficient condition for evaluate(M[i]) = evaluate(M)[n] |
|---|---|---|
| [P 200](VaultLast.lean) | H(1) | i = n |
| [P 210](VaultTagCopies.lean) | H(W_1) | i = n+1 |

The column 200 places sections starting at 111 side by side. [argument](VaultTape.lean) reads the root argument as a sum of W_s terms even when the lists of groups differ. The column 210 stacks copies of P, increasing the depth by 2 each time. By [insert](VaultTagLift.lean), each layer applies H once.

## After skipping the 211 groups at arbitrary height

Now take P to be SRO[k] followed by 111 and the groups above. Assume Groups.Placed k L and standardness of the matrix evaluated in each row. Define s as above.

    H = W_(W_(...W_s...))   (apply W exactly k+1 times)
    b = 0  (k = 0), H  (k > 0)
    F(x) = psi_0(b + psi_s(x))

| Matrix M | Value | evaluate(M[i]) = evaluate(M)[n] |
|---|---|---|
| [P 111](VaultSlopeGap.lean) | psi_0(H + W_w) | Never, for any i and n |
| [P 200](VaultHighExact.lean) | F(1) | Exactly when i = n for k = 0, or i = n+1 for k > 0 |
| [P 210](VaultHighDiag.lean) | F(W_1) | Exactly when i = n+1 for k = 0. Never for k > 0 |

Even without equality we can prove cofinality. Put t = evaluate(M). The following holds for every n.

    P 111          t[n+1] < evaluate(M[n+2]) < t[n+2]
    P 210, k > 0   t[n]   < evaluate(M[n+2]) < t[n+1]

This follows from [evaluating 111](VaultSlopeCap.lean) and [iterating 210](VaultOrbit.lean). In the latter case, M[n+1] evaluates to the result of applying F to psi_0(H) n times.

## Extracting the matrix under 200

Let lift add 2 to the first component only. Suppose D = P ++ lift(M) is standard and M starts with 000. Assume P 200 and P 210 are also standard.

- By [Diag.earlier](VaultProjection.lean), M is standard and rank(M) <= rank((P 210)[n+1]) < rank(D) for some n.
- If every matrix smaller than D is already certified, then [x < F(x)](VaultOrbit.lean) for x = evaluate(M). By [insert](VaultForestRow.lean), evaluate(D) = F(x). M may have any number of roots.
- If M has at least two columns, then for every i > 0 we have [evaluate(D[i]) = evaluate(D)[i]](VaultForestSucc.lean) when M ends in 000, and [evaluate(D[i]) = F(evaluate(M[i]))](VaultForestLimit.lean) otherwise. The latter case uses cofinality for M.

[VaultEmbed](VaultEmbed.lean) treats more general diagonal expansions. Suppose E = A ++ [(d+1,1,0)] is standard and the parent of the last column in the second component is the first column. For any M that is empty or starts with 000, we have

    A ++ liftBy(d+1, M) is standard  <=>  M is standard and M < E

Below E this map preserves order, strictly increases the rank of M, and keeps the image below E. For limit matrices M whose last column is nonzero, it commutes with every expansion. These results require no assumptions about the translation.

## Restarting at an internal 111

Let A be any nonempty single-rooted prefix, and B the part consisting of 111 and the 211 groups. If the last column of A refers to the subscript at the start of B, the evaluation of A also changes. Even then, by [Side.initial_eq](VaultJointEq.lean), fixing the referenced subscript s fixes the contribution b of the preceding columns to the root. Put F(x) = psi_0(b + psi_s(x)).

For a candidate first discrepancy, [Free.test](VaultFreeTest.lean), [Free.Cap.test](VaultFreeCut.lean), and [Joint.test](VaultJointTest.lean) check the shapes of A and B, that each matrix in the groups is standard and smaller than the original matrix, and that the required terms are standard, among other conditions. Under these hypotheses we can rule out the following candidates.

- A B lift(M) with M nonempty. Its value is F(evaluate(M)). [Free.bounds](VaultFreeSteps.lean) and [Joint.bounds](VaultJointSteps.lean) derive cofinality from the fundamental sequence of M. Multiple roots are allowed.
- D = A B 210. Its value is F(W_1). Without a reference from A to the start of B, [evaluate(D[i+1]) = evaluate(D)[i]](VaultFreeSeries.lean). With such a reference, [evaluate(D)[i] < evaluate(D[i+2]) < evaluate(D)[i+1]](VaultJointSeries.lean).

[VaultChecks](VaultChecks.lean) checks A = 000 111 211 200 and A = 000 111 211 210. Both lie outside the initial interval at the top of this page. These checks verify the hypotheses of the general theorems above. Rank preservation on the entire interval containing these examples was still open at this stage.

## Expanding a last column with positive second component and zero third component

Assume M is standard and every column except the first has positive first component. Number the columns from 0. Let r be the parent of the last column p in the second component.

### Copying from the first column

Suppose M = P (d+1,1,0) and r = 0. Let F(x) be [applyAt](VaultSocketRun.lean), which evaluates the first column of P (d+1,0,0) with the final o-value fixed at x. [Substitution](VaultSocketTree.lean) shows that for any nonempty single-rooted standard matrix B, appending B to P with its first components increased by d+1 gives a matrix evaluating to F(evaluate(B)) whenever the resulting matrix is standard.

    evaluate(M)      = F(W_1)
    evaluate(M[n+1]) = F^n(evaluate(P))

The formulas [before expansion](VaultSocketLimit.lean) and [after expansion](VaultSocketOrbit.lean) assume no rank preservation. If [Path.found](VaultSocketTest.lean) is true, the following also holds for all n.

    evaluate(M)[n] <= evaluate(M[n+2]) < evaluate(M)

The test examines the changing contributions of children along the path from the last column to the root and the [normalization conditions](VaultSocketFrame.lean). We proved that these conditions [apply to all iterates from the initial term onward](VaultSocketRead.lean).

### Copying from an arbitrary column

[Case.orbit](VaultPivotRead.lean) applies whether r is zero or positive. Let F_i(x) be the value of column i when the last o-value of M is fixed at x. Let s be the o-value of column r in M[2].

    o(M[n+2],r)      = F_r^n(s)
    evaluate(M[n+3]) = F_0(F_r^n(s))

The [dependency order](VaultPivotOrder.lean) allows computations independent of the last column and computations within later copies to run first. The [equations for these two parts](VaultPivotSplice.lean) show that increasing the copy count by one gives column p the old value of column r. This recurrence also assumes neither rank preservation nor standardness of terms.

If [Trace.found](VaultPivotTest.lean) is true, checking the position of diagonalization and the initial term yields the following [for every n](VaultPivotCover.lean).

    evaluate(M)[n] <= evaluate(M[n+3]) < evaluate(M)

This test covers changes in value that propagate from child to parent while all intermediate subscripts stay fixed. A negative result need not imply failure of cofinality.

We also count, column by column, [cases where normalization advances the iteration by one](VaultPivotAdvance.lean). The [examples](VaultPivotExamples.lean) include copying from a column other than the first.

## Last column (d,0,0) with positive d

Let r be the row-0 parent of the last column and r+L its position. M[n] contains n consecutive copies of a block of length L. Assume n >= 2 below.

- The [root values of the copies](VaultFlatValues.lean) all equal the same term u except for the last. Only the last copy takes the value v computed by dropping the last column of the original matrix.
- If the original r contributes to its parent's sum, then [all copies from the second onward](VaultFlatCount.lean) contribute. Omit the first only if it is the bump target and becomes topped after the last column is removed. The number k counted is n-1 in this case and n otherwise.
- These formulas apply to standard matrices whose original evaluation satisfies [Good3](VaultFlat.lean). The tests below check this condition as well.

Put x = evaluate(M) and y = evaluate(M[n]).

| Successful test | Conclusion | Example |
|---|---|---|
| [Horizontal.found](VaultFlatTest.lean), v = u | y = x[k] | [e.g. 000 111 210 320 400](VaultFlatExamples.lean) |
| [Horizontal.Short.found](VaultShortTest.lean), v smaller than u and [smaller](VaultShort.lean) true | x[k-1] <= y < x[k] | [e.g. 000 111 210 300](VaultShortExamples.lean) |
| [Horizontal.Delay.found](VaultDelay.lean), v = u, normalization absorbs the first contribution, k >= 2 | y = x[k-1] | [e.g. 000 111 210 320 300](VaultDelayExamples.lean) |

All three tests give sufficient conditions for a standard single-rooted M. The first checks [where normalization splits the argument](VaultFlatSplit.lean) at index 1 of the fundamental sequence and transfers the result to every positive index. The second strengthens the upper bound on the [sum of the copies](VaultShortSum.lean) using Buchholz’s relation Lhd. This ensures standardness after replacing the parent’s argument and lets us [carry both bounds to the root](VaultShortRead.lean).

## Copying one column in the third row

If M ends in (d,e,0) (d+1,e+1,1), then [the end of M[n+2]](VaultLadder.lean) consists of (d+i,e+i,0) for i from 0 through n+1. Let r be the first such position and V its subscript in M[2].

[Ladder.found](VaultLadderTest.lean) splits V into an infinite part B and a finite part k. It checks V = B+k and conditions including normalization along the path. For a standard single-rooted M, success implies the following for all n.

    o(M[n+2],r)      = psi_V(W_(V+n+1))
    evaluate(M[n+2]) = evaluate(M)[k+n+1]

In the [calculation at the end](VaultLadderTerms.lean), normalization eliminates the intermediate terms as subscripts increase by 1. The [calculation at the front](VaultLadderPrefix.lean) can be restricted to two copies. [Case.exact](VaultLadderRead.lean) combines the two.

Among the [examples](VaultLadderExamples.lean), 000 111 210 321 has k = 0, and 000 111 210 321 320 431 has k = 1.

There is also a [formula independent of the test](VaultLadderOrbit.lean). Define s(v) = sf(v+1), C(v,0) = sf(W_v), and C(v,n+1) = sf(psi_v(sumN([C(s(v),n)]))). Recomputing the first value of M[2] with its last output set to C(s(V),n) gives evaluate(M[n+2]).

## Copying an arbitrary number of columns in the third row

Let p be the position of the last column, r its row-2 parent, and L = p-r. Indices start at 0. Let D consist of the first p+1 columns of M[2]. Define F_i(x) by reevaluating column i of D with the last o-value fixed at x.

- By [Case.value](VaultThirdCut.lean), if M is standard and single-rooted and n >= 2, then evaluate(M[n]) = F_0(o(M[n],p)).
- By [Case.common](VaultThirdFixed.lean), the subscripts V and V' at r and p in M[n] are constant for n >= 2.
- If the evaluation of M[n] satisfies Good3, [Case.copied](VaultThirdCopy.lean) gives the next value from x = o(M[n],p).

      o(M[n+1],p) = shO(V,V',F_r(x))

[Case.step_iff](VaultThirdOrbit.lean) reduces Good3 at the next step to checks on the columns of D before p. If r = 0 and the last column of D is a direct child of the first, the [contributions of the other children](VaultThirdDirect.lean) remain fixed. [Root.loop](VaultThirdLoop.lean) uses their sum and the contribution of the new child to prove Good3 and the value formula together by induction.

| Sufficient condition | Conclusion for n >= 0 | [Example](VaultThirdExamples.lean) |
|---|---|---|
| [High.found](VaultThirdTest.lean) | x[n+1] < evaluate(M[n+2]) < x[n+2] | 000 111 210 300 111 |
| [Moving.found](VaultThirdExact.lean) | evaluate(M[n+2]) = x[n+2] | 000 111 210 210 111 |

Here x = evaluate(M). In the first row, x is psi_0(b + W_w), and the expanded value is [psi_0(b + psi_(n+1)(b))](VaultThirdHigh.lean). In the second, the [varying W_w lies within a sum or an argument of psi](VaultThirdMoving.lean).

### Copying from an internal position

We now drop the restriction r = 0. The following tests give sufficient conditions for standard single-rooted matrices. Both start from M[2] and simultaneously prove Good3 for M[n+2] for every n.

- [Rising](VaultRisingRoute.lean) handles V' = V+1. Let l be the finite part of V and put k = l+n+1. Then x[k] <= evaluate(M[n+2]) < x[k+1]. In [000 111 210 321 321](VaultRisingExamples.lean), for example, the subscripts increase through w+1, w+2, ... . We preserve both bounds at the parent using a [condition ensuring that the initial segment of the sum extracted by normalization stays constant throughout the interval](VaultRisingSplit.lean).
- [Stride](VaultStrideTest.lean) also covers other parents between r and the last column. For a fixed k and all n, evaluate(M[n+2]) = x[k+n+2]. For example, k = 0 for [000 111 211 111 211](VaultStrideExamples.lean) and k = 1 for 000 111 211 111 210 321 421.

Stride uses the fact that the fundamental sequence of the last subscript s advances by adding a fixed term. Starting with s[k+1] = V', [Jump.next](VaultStride.lean) gives conditions under which the substitution shf(V,V',s[k+n+1]) equals s[k+n+2]. The argument extends to [surrounding sums and psi terms](VaultStrideMove.lean), then to [evaluation of individual columns](VaultStridePath.lean), and finally to [evaluation of the entire matrix](VaultStrideRoute.lean).

### Changes of subscript at the last copy and its parent

- In row 0, [Layers](VaultLayersTest.lean) handles the case where the output X of the last copy is smaller than those of the intermediate copies. Let i = m-1 if the first copy does not contribute to the sum and i = m otherwise. For m >= 4, put k = i-2+d for the d used by the test. Then x[k] <= evaluate(M[m]) < x[k+1]. The test tries d = 1 and d = 0. This covers [normalization removing the first copy](VaultLayersFirst.lean) and [the last copy affecting multiple parents](VaultLayersPass.lean).
- In row 0, if the source is a leaf used to compute a subscript, the conditions of [Bumps](VaultBumpTest.lean) give evaluate(M[m]) = x[m+1] for m >= 2. For example, in [000 111 211 300 111 211 300](VaultBumpExamples.lean) the parent’s subscript is w^(m+1). [Each copy contributes](VaultBumpCopy.lean) 1 to the parent’s exponent and 0 to its sum.
- In row 1, [Raised](VaultPowerTest.lean) applies to examples such as [000 111 211 310 110 221 321 420](VaultLayersExamples.lean). We [prove for every iterate](VaultPower.lean) that the value X varying with the copies satisfies w^X = X and [substitute X into the subscripts of intermediate columns](VaultPowerPlug.lean) too. [Orbit.series](VaultPowerOrbit.lean) proves cofinality for the general iteration number n*(k+1)+i.
- In row 2, Rising allows c <= b for the argument c of the first copy and the fixed part b. [000 111 210 321 410 321](VaultLayersExamples.lean) illustrates c < b.

## Reading all three types of expansion using fixed matrices

In [Recurrence.formula](VaultRecurrence.lean), M is standard and single-rooted with last column other than 000 or 100, and n is any natural number. There is no assumption of Good3 or rank preservation.

    sequence(M,n) = evaluate(M[n+3])

The only matrices used to compute sequence are M and matrices built from at most three copies. The number of contributions to a sum or the number of iterations of a term varies with n.

- Row 0 uses [Weighted.Case.formula](VaultWeightedFormula.lean). In M[3], read the root of the middle copy n+1 times in the parent’s list of children. Do the same when a subscript calculation uses the same list. Combine the [correspondence of children](VaultWeightedKids.lean) and the [correspondence of bumps](VaultWeightedLink.lean) and apply them to the [evaluation equations](VaultWeighted.lean). The proof [allows for](VaultWeightedRoot.lean) the first copy being omitted from the sum.
- Row 1 uses [Pivot.Case.orbit](VaultPivotRead.lean) above.
- Row 2 leaves the subscript as a variable v. [Block.formula](VaultThirdUnconditional.lean) uses the following formulas.

      G(0,v)   = finishAt(v)
      G(i+1,v) = combine(v,G(i,next(v)))
      sequence(M,n) = F_0(G(n+1,V'))

  finishAt is the output of r in M[1] with subscript v at r. next is the subscript of p in M[2] with subscript v at r. combine(v,y) is the output of r in M[2] with the output of p additionally fixed at y. [next is independent of y](VaultThirdBoundary.lean). The proof uses [the equations after removing one copy](VaultThirdBlock.lean) and [agreement of subscripts before the copies](VaultThirdGlue.lean).

## A supremum condition equivalent to the full claim

By [Recurrence.complete_iff_layers](VaultLayersCases.lean), the claim on the full range is equivalent to the following condition. Restrict M to standard single-rooted matrices of length at least 2 with no 100 and with outsideLayers true.

> evaluate(M) is a standard term, and for each standard term y we have
>
>     y < evaluate(M)  <=>  y < sequence(M,n) for some n

At a first discrepancy, correctness for every smaller matrix already implies that the terms of sequence(M,n) are standard and strictly increasing. It remains to show that their supremum equals the original value.


[Rise.complete_iff_outsideLayers](VaultLayersCases.lean) proves the equivalence of [Complete](Forest.lean) and the following statement.

> For each M with outsideLayers M true and every natural number n there is a j >= n+2 such that evaluate(M) is a standard term and evaluate(M)[n] <= evaluate(M[j]) < evaluate(M).

Given M, n, and j the [test](VaultCheck.lean) is computable. Existence of j for every n remained open here.

Assuming a first discrepancy gives a [candidate shape](VaultCases.lean) and [restrictions on the prefix](VaultGuard.lean). [rest](VaultTail.lean) is what remains after skipping SRO[k] and, if 111 follows immediately, that column and the 211 groups. Only a remainder greater than R and [at least two columns long](VaultWide.lean) needs consideration. By [back](VaultReturn.lean), if the remainder starts with 200, its first component later returns to 1.

## Finite enumeration and the first discrepancy

[Sweep.list](VaultSweep.lean) enumerates standard single-rooted matrices without 100 of length at most n by extending prefixes. [mem_iff](VaultSweepExact.lean) proves exhaustiveness. [remain](VaultSweepCases.lean) filters this list by candidate shape and known sufficient conditions.

Running remain through length 8 gave just one result.

    000 111 211 300 210 111 211 300

[Carrier](VaultCarrier.lean) handles propagation of the change in subscript at column 5 to column 4 through a bump. In this example both columns 5 and 4 of M[n] have subscript w^(n+1). The column using the subscript can differ from the parent of the copy source. [refined](VaultSweepRefined.lean) also excludes [this case](VaultCarrierTest.lean). The bound of length 8 comes from running the enumeration.

[obstruction_iff](VaultObstruction.lean) shows that failure of the full claim is equivalent to the existence of a candidate satisfying one of the following conditions. For such a candidate all smaller standard matrices are correct, and sequence(M,n) is a strictly increasing sequence of standard terms.

1. evaluate(M) is nonstandard.
2. evaluate(M) <= sequence(M,n) for some n.
3. For some standard term y < evaluate(M), sequence(M,n) < y for all n.

## Resolving the comparison conditions for rows 0 and 1

Write p for the last column number, r for the copy source, o(i) for the output of column i, and v(i) for its subscript. Good3 means that o and v are standard terms at every column, and that the outputs of the children counted in each parent’s sum are nonincreasing from left to right.

[Truncation.erase](VaultTruncateApply.lean) concerns the matrix T obtained by deleting the last column of a standard matrix M. If M satisfies Good3 and all outputs o in T are standard terms, then T satisfies Good3 and each remaining column i satisfies

    o_T(i) <= o_M(i)    v_T(i) <= v_M(i)

The proof uses simultaneous induction on the call order for [computing subscripts](VaultTruncateSub.lean) and [computing outputs](VaultTruncate.lean). The children counted in T form an initial segment of those counted in M. Outputs before the last child counted in T agree. If the subscript of the last child changes, its argument in T is 0.

Put x = evaluate(M). For standard single-rooted M satisfying Good3, if all outputs of T are standard terms, the [sandwich bounds for both rows](VaultLowerRows.lean) give the following.

- For row 0, if r > 0 and M[k+3] satisfies Good3, then x[k+1] <= evaluate(M[k+3]) <= x. Comparing an intermediate copy with the last bounds the [parent’s output](VaultLocalCounted.lean) from above. For changes to subscripts we distinguish [parent](VaultLocalParent.lean) and [grandparent](VaultLocalGrand.lean), reducing both to the [sum after deleting the last column](VaultLocalDrop.lean).
- For row 1, if all outputs of M[m+3] are standard terms for every 0 <= m <= k, then x[k] <= evaluate(M[k+3]) <= x. We preserve the [upper bound](VaultLocalCap.lean) from the [initial comparison](VaultTruncateApply.lean). [Diagonal iteration at the copy source](VaultLocalDiagonal.lean) gives the lower bound.

Equality is allowed on the right. At the first discrepancy the expanded values are strictly increasing, so the upper bound for a later expansion makes the inequality strict. This is the argument of [obstruction_misses](VaultLocalTest.lean).

## Two statements sufficient for the full range

In [complete_of_good](VaultIsolate.lean), the following two statements imply rank preservation and inverse translation on the full range.

1. Every standard matrix satisfies Good3.
2. For each row-2 candidate M left by refined, for arbitrarily large n there is an s >= 0 satisfying the following bounds.

       X = o_M(r)
       fsD(X,natT(n+1)) <= o_{M[s+n+3]}(r) <= X

fsD is the fundamental sequence operation specifying the diagonalizing term. Using [the limit argument at the copy source](VaultUpperRow.lean) and [the columns left of r involved in evaluation](VaultLocalCut.lean), we [carry these bounds to the root](VaultLocalPropagate.lean). In [complete_of_regular](VaultIsolate.lean) we can restrict assumption 1 to candidates, their expansions, and related matrices. These two sufficient conditions were both still open in general.

## Splitting row 2 by the parents of the last column

Assume the candidate M and every M[n+1] satisfy Good3. The last position p = r+L has row-2 parent r and row-0 parent q. Put V = v_M(r) and X = o_M(r).

- Suppose q = r and no bump goes to the last column. [CountedRoot.bounds](VaultCountedBounds.lean) shows fsD(X,natT(k)) < o_{M[k+2]}(r) < X for every k. After [the inequality for deleting the last child](VaultBeforeLast.lean) and [the initial estimate](VaultCountedSeed.lean), apply the [upper bound](VaultFixedLimit.lean) to the [recurrence](VaultCountedForm.lean).
- Suppose q = r and p-1 bumps to p. By [Upgrade.orbit and bound](VaultUpgradeBounds.lean), applying sh(V,V+1) m times to the argument at r in M[1] gives its argument in M[m+1]. If k <= m+1, then fsD(X,natT(k)) <= o_{M[m+1]}(r) <= X.
- If q != r, then r is the row-0 parent of q and p is the bump of q. If r counts q in its sum and the argument B before q is invariant under sh(V,S), [Middle.bounds](VaultMiddleBounds.lean) gives the same strict bounds as in the first case. Here S is the subscript at q in M[2].

[Thin.Basic and Thin.Context](VaultThin.lean) use only matrix structure, consistency of evaluation, Good3, evaluation order, and inequalities for deleting one column. [replay](VaultReplayProof.lean) substitutes constants in existing Ytosk proof terms and propositions and has the kernel check each result as a new theorem. Where stronger original assumptions prevent this, we supply [separate proofs](VaultThinMiddle.lean).

[complete_of_gaps](VaultNarrowRoot.lean) restricts the row-2 comparison condition to [Gate.Missing](VaultGate.lean). The remaining cases have q != r and satisfy one of the following.

1. The bump goes from q-1 to q, and q is omitted from the sum at r.
2. The sum counts q, but B varies, UpgSibV fails, and some uncounted child d before q satisfies v_M(d) <= S.

Any counterexample must meet these conditions. A matrix meeting them need not be a counterexample.

## A common recurrence for q != r

Whether or not q is counted, assume M and M[n] (n >= 2) satisfy Good3. Let G be 1 plus the sum of the bump contributions at q excluding the last column p. Put S = V + w^G. Let X_n be the argument of the output at r in M[n].

    o_{M[n]}(r) = psi_V(X_n)
    X_(n+1) = sh(V,S,X_n)
    o_{M[k+2]}(r) = psi_V(sh(V,S)^k(X_2))

Examining [parents and children after expansion](VaultIndirectLayout.lean) shows that in M[n] the last child counted by r is q, and the only child counted by q is p. By the [subscript calculation](VaultIndirectLevels.lean), r has subscript V and both q and p have subscript S. The outputs of children counted by r before q are independent of n.

Let B be the argument formed from those children alone. [X_n exceeds B and every summand is at least psi_S(0)](VaultIndirectFrame.lean). Hence every summand of sh(V,S,X_n) is at least psi_(S+1)(0). Normalization at both q and r therefore returns sh(V,S,X_n) itself. [Indirect.orbit](VaultIndirectOrbit.lean) applies this recurrence for arbitrary k.

### Comparing all k using finitely many terms

[Indirect.test](VaultIndirectTest.lean) pairs the argument of o_M(r) with X_2 and [follows the right edge](VaultIndirectRoute.lean).

- For sums, check that the first summands agree and are fixed by sh(V,S), then compare the remainders.
- When entering the argument of psi_a, check that the subscripts a agree, V < a, and shf(V,S,a) = a.
- If the original term is psi_U(0) with U = V + w^(G+1), it suffices that the other term’s leading subscript t be standard and V < t < U.
- If the original term is psi_A(0) and the other term’s leading subscript D is standard with V < lev(D), we can compare the interiors of A and D by the same rules. In this range shf and sh agree and iteration stays in range. In the [example](VaultIndirectExamples.lean) 000 111 211 310 111 211, this rule descends one level into the subscript.

If the test succeeds, [Route.bounds](VaultIndirectSandwich.lean) gives the following for every k.

    fsD(o_M(r),natT(k)) < o_{M[k+2]}(r) < o_M(r)

In [complete_of_finite_tests](VaultRouteGap.lean), Good3 on all standard matrices and success of this test on the remaining matrices suffice for the full result. Each individual test is finite, but matrix length is unbounded. Test failure alone does not give a counterexample.

## Positions to examine in the induction for Good3

[Sound](VaultExtensionSound.lean) pairs Good3 with FrameOT. FrameOT requires the parent term to be standard at every intermediate stage as the children enter the sum from the left. This strengthens the Good3 assumption.

Let p be the last column number of M and T = M.take p. Suppose T is Sound. Let i be the first problematic parent in M, taking “first” in the [order of evaluation calls](VaultExtensionSound.lean). The subscript at i and values of the children counted by i are already standard terms.

- By [Data.agree](VaultExtension.lean), computations unaffected by appending the last column agree in T and M. This requires no Good3 for M.
- When the [new last column p](VaultReadyLeaf.lean) itself is counted, p preserves the standard form of its parent and [does not exceed the output of any earlier sibling](VaultReadySibling.lean).
- Only the two types in [Candidate](VaultExtensionEdges.lean) may require checks among the children j counted by i. Both have j < p.
  1. A child j newly counted in M and omitted in T. This is the row-0 parent of p and the last child counted by i.
  2. A child j already counted in T whose value has changed. In M at most one child is counted after j.

[Probe](VaultReady.lean) checks two properties.

1. If a is the preceding counted child, then o_M(j) <= o_M(a). For previously counted children this is needed only [when the value increases](VaultExtensionPair.lean).
2. The [component bound](VaultExtensionSafe.lean) when v_M(i) < v_M(j). Write the output of j as psi_s(y) and the parent’s argument just after incorporating j as D. At the level of the parent’s subscript, all components of y must be at most D, and if D != y all components of s must also be at most D.

[all_sound](VaultReadyScan.lean) proves equivalence between Sound for all standard matrices and the local induction condition Scan. [complete_of_scan](VaultReadyScan.lean) derives the full claim assuming Scan and success of Indirect.test on the matrices left in RootGap. Both assumptions were still open in general here.

## Tracking components when appending the last column

In [Review](VaultWalkReview.lean), the induction hypothesis includes the ordering of child outputs for parents computed before i. We also require the components of s to be at most D even when D = y and normalization removes the subscript s. This stronger property is [Valid](VaultWalkBound.lean). The equivalence in review_iff is between Valid on all standard matrices and Review.

### Columns newly included in the sum

Suppose the subscript of column j is the target of a bump from j-1. When j is counted, let d be the preceding counted sibling.

1. [previous](VaultWalkPath.lean) proves existence of d and of a path following the final contribution from the computation of o(d) to that of v(j). When the immediately preceding sibling is skipped, the path goes back to the preceding subtree that uses that sibling’s subscript. There is no bound on the number of siblings skipped.
2. [guard](VaultWalkGuard.lean) preserves row-1 ancestry and [through_bump](VaultWalkBump.lean) preserves components of the last grandchild used in the subscript. By [carry](VaultWalkCarry.lean), the components of v(j) visible to parent i occur in the argument of the output of d or, when that argument is 0, in its subscript.
3. [stored](VaultWalkStored.lean) shows that all these components already occur in the parent’s argument B before j is incorporated. Only the children to the left and the parents already computed require order conditions.

A column j < p first counted in M after being omitted in T [is such a bump target and counts either no children or only p](VaultWalkFresh.lean). [The only possible component of its argument is 0](VaultWalkZero.lean). Thus if the parent is standard at B, [fresh_bound](VaultWalkRisk.lean) gives both component conditions for j. **The comparison with siblings must still be checked separately.**

### Previously counted columns

[grow](VaultWalkGrowth.lean) shows that appending the last column cannot decrease any subscript or output called before the output of i. It does not require Good3 for all of M. The proof uses simultaneous induction for [subscript comparison](VaultWalkSub.lean) and [comparison of the last counted child](VaultWalkMove.lean).

By [Risk](VaultWalkRisk.lean) and [split_risk](VaultWalkSplit.lean), at a first failure of the component inequalities the output of some j counted in T strictly increases, and one of two cases occurs. Let a = v_M(i), s = v_M(j), o_M(j) = psi_s(y), and D be the argument just after adding j. Assume a < s.

- **The subscript increases.** In T, j is topped, meaning it has no child or its last child is a bump. The subscript s increases, there is no bump from j-1 to j, and either row 2 at j is nonzero or j itself bumps to another column. The component exceeding D is in s. The components of [the argument in this case](VaultWalkTop.lean) are at most 1 or are components of s.
- **The subscript stays fixed.** In T, j is not topped. The component exceeding D is visible in y at level a but hidden at level s. It is neither a component of s nor one of the argument at j in T. The comparison in [advance](VaultWalkBound.lean) keeps the old components within the bound.

Combining [holds](VaultWalkList.lean) with [complete_of_review](VaultWalkReview.lean) leaves three sufficient conditions for the full range. Pairs compares siblings, Clear excludes the two failures above, and Indirect.test must succeed on the row-2 cases in RootGap. At this stage all three were still open in general.

### A necessary and sufficient condition on all standard matrices

[good_iff](VaultWalkRecover.lean) proves the equivalence of Good3 on all standard matrices and Review.

- By [retained](VaultWalkRetained.lean), if a component of a changed subscript violates the bound, normalization does not remove the subscript. [regular](VaultWalkRegular.lean) gives equivalence between Sound on the full range and Review.
- [recover](VaultWalkRecover.lean) recovers standardness of the parent just before incorporating j. If j was previously counted, the same sum occurs in T. If newly counted, j is the last child. If the preceding sum B is nonempty, then y < o(j) <= B, no rewriting occurs, and B is an initial segment of the final argument. Assuming Good3 throughout, induction on length gives Sound throughout.

### Subscripts and outputs of siblings

[Twins](VaultWalkAnchor.lean) requires that when two consecutive children of the same row-0 parent have identical columns with row 1 higher than their parent’s and row 2 equal to 1, the right subscript be at most the left. This comparison includes children omitted from the sum. We call Twins on all standard matrices Matching. **Matching itself remained open at this point.**

- [different](VaultWalkColumns.lean) shows that when two counted children have different columns, the right subscript is strictly smaller than the left unless the right child j refers to j+1. This needs no Twins.
- [next_le](VaultWalkForward.lean) uses the sibling immediately before j+1 and Twins to handle references to j+1 as well. [subs](VaultWalkTwins.lean) shows that subscripts of counted children are nonincreasing. For a newly counted child, [fresh_pair](VaultWalkTie.lean) preserves the order of outputs even when the subscripts agree.
- Thus [Ties](VaultWalkPairs.lean) only needs to compare arguments when the previously counted right child’s output increases, both columns and subscripts agree, and the right child has a nonempty sum.
- [complete_of_twins](VaultWalkReduce.lean) derives the full conclusion from Matching, the local conditions Ties and Clear, and HiddenTest. Under Good3, Twins gives UpgSibV, eliminating the row-2 cases of RootGap in which q is counted. HiddenTest requires success of Indirect.test when q is omitted.

### Consequences of a bound violation in the subscript

Assume Twins below. Suppose i counts j and a = v(i) < s = v(j).

1. [narrow](VaultWalkNarrow.lean) considers the subscript of a column with row 1 above the parent’s and row 2 equal to 1. Its leading level is at most the parent’s subscript, or else the subscript has the form W_t and the only component visible from a level above the parent is 0. [Low grandchildren](VaultWalkLow.lean) have subscripts at most the parent’s, and a [high grandchild](VaultWalkHigh.lean) is the last leaf. A high term [absorbs the preceding low terms](VaultWalkLevel.lean).
2. By [right and risk_row](VaultWalkRight.lean), when the bump goes to j+1, the only possible component of s visible at a is 0. In the InIndex case, j has row 1 above that of i and row 2 equal to 1.
3. [excess_omega](VaultWalkExcess.lean) shows that when every summand of D exceeds the argument of a power, a component of the power at least D implies the presence of such a component in the argument. [from_grand](VaultWalkGrand.lean) traces it back to the output of a child of the bump. For a high leaf, [relay](VaultWalkRelay.lean) moves to the right sibling’s subscript, decreasing the call rank.
4. By [index_return](VaultWalkStrict.lean), a bound violation in InIndex gives a column q equal to j or a right sibling of j, a child d of its bump, and a child k of d with v(k) = a and psi_a(D) < o(k). Equality would contradict standardness of the output of k.

### Reducing the argument case to the same comparison

[Hidden](VaultWalkHidden.lean) describes the origin of a large component visible at level a and hidden at level s. It requires a psi with subscript at least a and below s and argument at least D in a position visible at level a. Using the fact that every summand of D is at least W_s, we trace back through [sums and normalization](VaultWalkPieces.lean), [powers](VaultWalkPower.lean), and [evaluation calls](VaultWalkSources.lean).

Descend from j only while row 1 stays above that of i. Treat the part under the bump of j separately. In this range [columns with children have subscripts at least s](VaultWalkFloor.lean). Such a column therefore cannot itself form the psi above. If the path moves to a right sibling’s subscript, use the result for subscripts. The [first column whose row 1 is at most that of i](VaultWalkExit.lean) has subscript at most a. A large component can be visible there only when the subscript equals a.

By [trace](VaultWalkTrace.lean) and [both](VaultWalkBoth.lean), either type of failure implies the existence of a column k with the following properties.

- It is the first column below j where row 1 returns to or below that of i, or one where it does so immediately below the bump of a right sibling of j. [Reentry](VaultWalkBack.lean) specifies the precise position.
- Its output is computed before the output of i, with v(k) = a and o(k) > psi_a(D).

[complete_of_returns](VaultWalkCriterion.lean) collects the sufficient conditions for the full range into Matching, Comparisons, and HiddenTest. Comparisons consists of Ties and ReturnBound, which requires o(k) <= psi_a(D) for k in the positions above. ReturnBound does not assume the existence of a component exceeding the bound. Necessity of this condition has not been shown.

### Comparing expanded columns without repeated computation

Restrict attention to row 2 with q omitted by r. Let p be the last position, q its row-0 parent, and r its row-2 parent, distinct from q. Indices start at 0.

    P = first |M| columns of M[2]
    V = v_M(r)
    G = 1 plus the sum of bumpTerm for children of q before p
    S = V + w^G
    X = argument of the output psi_V(X) at r in M
    B = argument at r in P after counting the children before q
    Y = argument of the output psi_V(Y) at r in M[2]

The [original subscript at q](VaultSeedTarget.lean) is V + w^(G+1) and the [subscript at q in P](VaultSeedLower.lean) is S.
[Seed](VaultSeedSound.lean) is a Route between X and B. Only matrices of the same length as the original are needed to state it.

- [prefix_le](VaultSeedPrefix.lean) shows that the argument in M[1] is at most B. If B is nonzero, [pair](VaultSeedPair.lean) shows that Y is at most the shift of B or extends B by a suffix. In the first case, the kth and (k+1)st shifts of B bound the kth shift of Y. In the second, appending the suffix preserves Route. By [seed_bounds](VaultSeedSound.lean), Good3 on all standard matrices and Seed imply strict bounds for every k.
- Under Good3 and Twins, [fixes](VaultSeedFixed.lean) shows that the shift fixes X even if there are references to q.
- By [Fork.same](VaultSeedFork.lean), if the same parent in M and P counts the same child before q, its subscript and the sequence of outputs preceding that child agree.

### How far to follow the children

Assume Matching and Good3 on all standard matrices. Let d be the last child counted by r. [front](VaultSeedFront.lean) proves existence of d and a path from its output to the subscript of q.

- If d counts no children, [follow](VaultSeedFollow.lean) and [Front.linked](VaultSeedFront.lean) give a chain of sibling references from d to q. The intermediate siblings need not be counted. Each step moves from a high leaf under a bump to the next sibling j. Then [Link.value](VaultSeedTower.lean) gives v(d) = W_(v(j)). Reading the same structure in P, [linked](VaultSeedLinked.lean) derives Seed with no bound on the number of steps.
- If d counts children, its last counted child is e in [Flat](VaultSeedFlat.lean). Its row-1 parent is r and its row 2 is 0. If e counts no children, [Flat.jump](VaultSeedJump.lean) moves to the sibling at e+1, and the same path as above continues to q. [normalize](VaultSeedLow.lean) compares normalization when the last term’s subscript is at most the parent’s. [terminal](VaultSeedTwo.lean) gives Seed.

[complete_of_deep](VaultSeedCriterion.lean) gives the full conclusion from Matching, Comparisons, and Seed in the remaining case, where r, d, and e all count children. An example is 000 111 211 210 310 111 211 with r = 0, d = 1, e = 3, and q = 5.

### Following counted children to the end

[constant](VaultSeedLaneRoot.lean) handles paths along last counted children where row 1 stays equal to that of d at every depth. Using [Route.no_fixed](VaultSeedNoFixed.lean) to exclude fixed points of the shift between the terms being compared, [Tail.up](VaultSeedNormalize.lean) and [Context.resolve](VaultSeedLast.lean) also handle changes in row 1 along the path. For example, in 000 111 211 210 321 420 410 111 211 we have r = 0, d = 1, and q = 7. Row 1 along the path 0, 1, 3, 4, 6 is 0, 1, 1, 2, 1. The terminal column 6 has the same height as d, giving Seed in this case.

The sufficient conditions in [complete_of_tips](VaultSeedHigh.lean) are Matching, Comparisons, and HighTips. HighTips concerns a terminal column j that counts no children and has row 1 above that of d. Writing a and b for the subscripts of j in M and P respectively, it asks for a Route between psi_a(0) and psi_b(0).

### Removing the assumption on terminal heights

[complete_of_order and complete_of_comparisons](VaultSeedReduction.lean) dispense with HighTips. The first derives Complete from Matching and Good3 on all standard matrices, the second from Matching and Comparisons. No additional inequalities for fundamental sequence expansions are needed. These theorems remain conditional.

[Context.solve](VaultSeedSolve.lean) uses induction on the rank of the call computing a column’s output. Even from a column with high row 1 and no counted children, [highEnd](VaultSeedEndJump.lean) and [highBump](VaultSeedEndBump.lean) lead back to an output call of strictly smaller rank.

- Extracting the output x of the last grandchild with [calc_bump](VaultSeedBumpValue.lean) gives subscript s + w^(B + w^(C + x)), where s is the row-1 parent’s subscript, and B and C are the preceding outer and inner sums respectively.
- By [parentFixed](VaultSeedBehind.lean), [sameBumps](VaultSeedEarlier.lean), and related results, s, B, and C agree on both sides and are fixed by the shift. [Route.cut](VaultSeedCut.lean) retains the left summands up to the same position on both sides. [PairOT.powerSum](VaultSeedPowerSum.lean) preserves the properties needed for the next sum comparison after exponentiation.
- [bumpIndex](VaultSeedBumpIndex.lean) goes back through two powers to the original subscript. [from_matching](VaultSeedAll.lean) gives Seed for arbitrary lengths.

### Removing sibling comparison from the global assumptions

By [matching](VaultOrderMatching.lean), Good3 for all standard matrices implies Matching. [earlier](VaultOrderEarlier.lean) handles siblings present before expansion, and [step](VaultOrderStep.lean) handles arbitrary siblings, including those across copy boundaries. In the indirect case, [from_matching](VaultSeedAll.lean) requires Twins only for the original matrix. Induction on generation by expansion therefore supplies the assumption. [complete_of_regular](VaultOrderMatching.lean) has just one hypothesis, Good3 on the full range.

### Splitting Good3 into standardness of outputs and row-2 roots

[regular_iff](VaultRegularEquiv.lean) proves that Good3 on all standard matrices is equivalent to the conjunction of two conditions.

- Every column output is a standard term. Standardness of subscripts follows.
- [Centres](VaultRegularCentre.lean) holds. For a matrix M satisfying Good3 and expanding in row 2, let r be the last column’s row-2 parent. For n at least 2, the children counted by r in M[n] have nonincreasing outputs and the output of r is at most its output in M.

For row 0, [flat](VaultRegularFlat.lean) and [earlierStep](VaultRegularShort.lean) show that standardness of outputs and Good3 for the original matrix suffice. For row 1 this follows from [pivot](VaultRegularPivot.lean). At each old column in row 2, [old](VaultRegularOld.lean) uses the call ranks of outputs and subscripts to prove the ordering of children and the upper bound on values together. [copy2](VaultRegularCopy.lean) and [copied](VaultThirdCopy.lean) handle the new columns. The combined result [complete](VaultRegularEquiv.lean) remains conditional.
