[← Back](../README.md) | [Chinese (Simplified)](Weak-zh-Hans.md) | [Chinese (Traditional)](Weak-zh-Hant.md) | [English](Weak.md) | [Japanese](Weak-ja.md) | [Korean](Weak-ko.md)

# Where Ytosk evaluation agrees with BMS rank

[Next interval](Grove.md) | [Previous interval](Fan.md) | [Search correctness](Locate.md) | [Interval proof](WeakFaceCut.lean) | [Goal for the full range](Forest.lean)

## Interval proved

Write each column as three digits. Let w denote omega, W_i denote psi_i(0), and + denote ordinal addition.

    F = 000 111 210 200
    R = 110 221 320 300
    C = F R 210
    D = F R 210 300
    t = psi_w(W_w + 1)
    v = psi_0(t + psi_1(t + W_1))
    u = psi_0(t + psi_1(t + psi_1(1)))

[Stairs.run_iff](WeakFaceCut.lean) proves that throughout the interval from 0 through u, including both endpoints, the interval inverse returns M exactly when M is a standard matrix at or below D representing the input term under Ytosk’s Val.

- Stairs.rank_val proves that on this interval Term.val of the input term equals the bmsAllL 2 rank of the output matrix.
- Stairs.locate_iff_rank shows that if the input term is at most u or the candidate matrix is at most D, prefix search returns that matrix exactly when the ranks agree.
- By Stairs.steps and Stairs.fs_eq, D[k] evaluates to u[k] for every k.

## Repeated columns

For natural numbers k and n, the following matrix and term correspond. A ^ after a column indicates the number of repetitions.

    M(k,n) = F R 210^k 200^n
    a(k,n) = psi_0(t + psi_1(t + W_1 * k + n))

Stairs.point_tree proves the evaluation and the result for all expansions. Stairs.point_run shows that prefix search on a(k,n) gives M(k,n). All M(k,n) are below D, and D[k] is M(k,0).

[WeakSeries](WeakSeries.lean) uses the fact that when the last column is 200, the segment starting at the preceding depth 1 repeats. For instance, in [Repeat.line_value](WeakSeriesCut.lean) the jth expansion of M(1,1) consists of F followed by j copies of R 210, with value a(1,1)[j].

[WeakFace](WeakFace.lean) and [WeakFaceRead](WeakFaceRead.lean) give conditions under which later columns do not change the reading of the initial segment. [WeakFaceLevel](WeakFaceLevel.lean) handles appending 200 and [WeakFaceBuild](WeakFaceBuild.lean) handles appending 210. [WeakFaceStandard](WeakFaceStandard.lean) and [WeakFaceOrigin](WeakFaceOrigin.lean) prove the required standardness.

## Intermediate endpoint C

[Quad.run_iff](WeakQuadCut.lean) proves that the interval inverse returns M exactly when
M is a standard matrix at or below C representing the input term under Ytosk’s Val.
The upper endpoint C has value v. Both 0 and v are included.

- Quad.rank_val proves that on this interval Term.val of the input term equals the bmsAllL 2 rank of the output matrix.
- Quad.locate_iff_rank also applies to prefix search starting at SRO. If the input is at most v or the candidate M is at most C, the search with a step count determined by the number of columns of M returns M exactly when the ranks agree.
- Quad.line_value shows that C[n+1] evaluates to v[n] for every natural number n. C[0] is the empty matrix.

## Matching expansions to fundamental sequences

For a single-rooted matrix P, [WeakRoot](WeakRoot.lean) and [WeakGraft](WeakGraft.lean)
distinguish the term Snoc.arg P, obtained by summing contributions of the root’s children, from the argument b of psi_0 after normalization.
For intermediate terms we use Form from [WeakForm](WeakForm.lean).
[WeakNormalize](WeakNormalize.lean) proves Form (sf x) and sf (sf x) = sf x for any term x.
We check standardness of the final value with isOT.

1. [WeakQuad](WeakQuad.lean) shows that the nth expansion of P R consists of P 110 followed by n copies of 221 320. Comparing the value of each expansion with the fundamental sequence establishes conditions under which P R evaluates to psi_0(b + psi_1(t)).
2. [WeakQuadTail](WeakQuadTail.lean) appends D to P R after increasing the first component of each column of D by 2. If D evaluates to x, then under the stated conditions the result has value f_b(x) = psi_0(b + psi_1(t + x)). Tail.build in [WeakQuadBuild](WeakQuadBuild.lean) requires standardness of the resulting matrix, order conditions on terms, and proofs for P and D.
3. [WeakQuadEnd](WeakQuadEnd.lean) shows that the nth expansion of P R 210 evaluates to the nth iterate of f_b at 0. To construct expansion n+1, use the matrix from the previous stage as D in step 2. For P = F we have b = t and can prove all the conditions.

## What remains for the full range

[Forest.Complete](Forest.lean) combines existence, surjectivity, and rank preservation of the inverse on all countable standard terms. The full result was still open at this stage.

[WeakInsertRank](WeakInsertRank.lean) shows that appending 110 and D shifted as above to a matrix of rank eps(a) gives rank eps(a + w^rank(D)) under the theorem’s standardness and shape conditions. Here eps enumerates epsilon numbers.
[WeakZeta](WeakZeta.lean) iterates this argument, giving conditions under which appending 110 210 yields the least fixed point of eps above the preceding rank.
By Cap.zeta_iff, assuming the result for all smaller matrices, we may restrict attention to matrices above F whose ranks are limits of fixed points of eps.

[WeakBlocks](WeakBlocks.lean) and [WeakQuadStandard](WeakQuadStandard.lean) narrow the same global goal by matrix shape.
By Quad.bounds_iff, it remains to prove the following for every M satisfying Blocks.Pending Quad.rule, assuming the result for all smaller matrices.

    isOT (evaluate M) = true
    for every k there exists n >= k+2 such that
    (evaluate M)[k] <= evaluate (M[n]) < evaluate M

The condition on the right is [Remaining.At](Remaining.lean). The expansion indices need not agree.


[WeakHigher](WeakHigher.lean) and [WeakFaceCut](WeakFaceCut.lean) allow us to use the results for all k and n simultaneously. Stairs.bounds_iff restricts the check above to Stairs.PendingAll. This means that Blocks.Pending holds for every combination R 210^k 200^n. By Stairs.complete_above, assuming the result for all smaller matrices, it suffices to prove standardness of the evaluation and equality of ranks for the remaining matrices above D.
