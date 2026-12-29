[← Back](../README.md) | [Chinese (Simplified)](Normal-zh-Hans.md) | [Chinese (Traditional)](Normal-zh-Hant.md) | [English](Normal.md) | [Japanese](Normal-ja.md) | [Korean](Normal-ko.md)

# Rank preservation on branches with finite subscripts and normalization

[Rank proof strategy](../../../rank.md) | [Previous interval](Levels.md) | [Examples](NormalExamples.lean)

Let w denote the least infinite ordinal and W_a denote psi_a(0).
Set P = (000)(111) and V(x) = psi_0(W_w + psi_1(x)).

## Intervals admitting the inverse

| Upper endpoint | Corresponding matrix | Inverse |
|---|---|---|
| V(W_3 + W_1) | P (110)(220)(330)(210) | [After.segment](AfterCut.lean) |
| V(W_w) | P (110)(221) | [Ridge.segment](RidgeCut.lean) |

For each closed interval from 0 to the indicated endpoint, we proved in Lean the bijection onto standard matrices, rank preservation, cofinality and correctness of search from SRO.
We use Ytosk's Val and bmsAllL 2 from googology-lean.
No assumption of global descent or cofinality is needed. There are [counterexamples](../README.md) to single-step preservation and commutation.

The following are the main theorems in [RidgeCut.lean](RidgeCut.lean).

| Theorem | Result |
|---|---|
| Ridge.run_iff | Characterizes when the inverse returns a matrix by standardness, lexicographic comparison with the upper endpoint and Val |
| Ridge.rank_val | The bmsAllL 2 rank of the output equals Term.val of the input |
| Ridge.run_iff_rank | Rank equality suffices for the test whenever the term or matrix lies in the interval |
| Ridge.search_iff | On terms in the interval, successful bounded search is equivalent to the result of the interval inverse |
| Ridge.run_stairs | V(W_(n+2)) maps back to P followed by a staircase of length n+2 starting at (110) |
| Ridge.run_child | V applied to n+1 iterations of psi_(k+2) on 0 maps back to expansion n+1 of a staircase of length k+3 |

## Why track normalization?

For instance, inside P (110)(220)(330) we cannot use psi_1(psi_2(W_3)) directly.
Ytosk's sf changes it to psi_1(W_3). Computing the value as a function of staircase length alone
leaves open whether the procedure works for arbitrary branches below it.

In [NormalFrame.lean](NormalFrame.lean), Run carries two values at each node.
The sum x lists the normalized child contributions. The value b is the result of spArg a 0 x using the parent subscript a.
By Run.read and [RecordSum.lean](RecordSum.lean), when reading the same subtree inside a larger matrix,
the child contributions still agree with the summands of x. Frame records the order and normal form conditions before and after appending the rightmost child.
[NormalFocus.lean](NormalFocus.lean) uses the parent conditions for standard matrices to classify expansions at the rightmost node.

## Proof outline

1. When the last column has a positive finite subscript, trace back to the row-1 parent.
   Branch.drop in [NormalBranch.lean](NormalBranch.lean) compares the value after deleting the last column with the first fundamental sequence term.
   Starting there, [NormalCopies.lean](NormalCopies.lean) copies the same branch with shifts.
   [NormalSpan.lean](NormalSpan.lean) proves that copying begins at the BM4 parent.
2. If normalization removes an intermediate node, the fundamental sequence index may shift by one.
   [NormalDiagonal.lean](NormalDiagonal.lean) and [NormalActive.lean](NormalActive.lean) track the shift,
   and [NormalRoot.lean](NormalRoot.lean) proves that the value with n+2 copies is strictly below the original value and at least fundamental sequence term n.
3. When copying begins at the start of the matrix, use the countable matrix from the preceding expansion for the next copy.
   [NormalZero.lean](NormalZero.lean) and [NormalCap.lean](NormalCap.lean) handle this case.
4. For a final countable subtree representing a limit, [NormalLimit.lean](NormalLimit.lean) approximates using its fundamental sequence.
   For a successor, [NormalRepeat.lean](NormalRepeat.lean) copies the parent along with it.
   [NormalSequence.lean](NormalSequence.lean) derives the result for all expansions from these cofinal sequences.
5. In [NormalResolve.lean](NormalResolve.lean), resolve uses well-founded induction on BM4 expansion.
   For atomic matrices, exhaust shows that this representation covers all smaller standard matrices.
   In [NormalRidge.lean](NormalRidge.lean), Ridge.tree and Ridge.range use staircases of arbitrary length to handle the upper endpoint and the interval below it.

## Gap to the full domain

In [RidgeGaps.lean](RidgeGaps.lean), complete_above_ridge reduces the global claim to two proofs.
Here P is a general prefix satisfying Gaps.High.

- Further columns follow P (110)(221).
- The column immediately after [pack](Branches.md) is (111), (200) or (210).

Rank preservation for all standard matrices on these branches still requires proof.
