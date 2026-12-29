[← Back](../README.md) | [Chinese (Simplified)](Spire-zh-Hans.md) | [Chinese (Traditional)](Spire-zh-Hant.md) | [English](Spire.md) | [Japanese](Spire-ja.md) | [Korean](Spire-ko.md)

# Rank preservation through 000 111 210 210 110 221 320 300 411 510 510 210 320 430

[Previous interval](Inlay.md) | [Rank and inverse translation](SpireCut.lean) | [Partition of the remaining interval](OmegaPartition.md)

As before, three digits represent one column. We use these abbreviations.

    Q = 000 111 210 210 110 221 320 300 411 510 510
    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    V(x) = psi_0(A + psi_1(B + x))

| Upper endpoint (matrix) | Corresponding term | Proof |
|---|---|---|
| Q 210 310 400 | V(psi_1(psi_1(1))) | [Previous interval](InlayCut.lean) |
| Q 210 320 | V(psi_1(W_2)) | [SpirePair](SpirePair.lean) |
| Q 210 320 430 | V(psi_1(W_3)) | [SpireTriple](SpireTriple.lean) |

Rank preservation holds for all standard matrices up to and including the endpoint in the last row.
For all countable standard terms up to the corresponding term, we also obtain correctness of search from SRO and prefix search, surjectivity, and cofinality.
In Lean, import `Inverse.SpireCut` and use `Ytosk.Inverse.Spire.Bound`.
The main theorems are `rank_all`, `rank_val`, `search_iff`, `locate_iff_rank`, `onto`, and `cofinal`.

## Expansions at the two endpoints

| n | (Q 210 320)[n] | (Q 210 320 430)[n] |
|---|---|---|
| 0 | Q | Q 210 |
| 1 | Q 210 | Q 210 320 |
| 2 | Q 210 310 | Q 210 320 420 |
| 3 | Q 210 310 410 | Q 210 320 420 520 |

On the left, take n columns starting with 210 and keeping the second component at 1. On the right, append n columns to 210, starting with 320 and keeping the second component at 2. In both sequences the first component increases by 1 each time.

The nth term of the fundamental sequence corresponds to **n+1 copies** on the left and **n copies** on the right.
[eval_child](SpirePair.lean) and [step_eval](SpireTriple.lean) establish the following equalities for every natural number n.

    evaluate((Q 210 320)[n+1])   = V(psi_1(W_2))[n]
    evaluate((Q 210 320 430)[n]) = V(psi_1(W_3))[n]

## A general theorem for arbitrary finite subscripts

[forest_rank](SpireCut.lean) is independent of the particular endpoint. Suppose a matrix M and a term x satisfy three conditions.

1. `Levels.Word 3 M x` holds. This represents a forest of positive finite subscripts starting at depth 3. At a leaf we may also place the matrix of a countable term whose translation has already been verified, lifted by the depth of that leaf.
2. D = Q 210 M is a standard matrix.
3. V(psi_1(x)) is a standard term.

Then D evaluates to V(psi_1(x)), and the ordinal denoted by this term equals the rank of D. Rank is also preserved for all standard matrices below D. There is no uniform bound on subscript size or nesting depth.

The key step is [finite_indices](SpireGeneral.lean), which uses well-foundedness of the term order (`wf_OT`). [SpirePath](SpirePath.lean) follows the final term, and [SpireFactor](SpireFactor.lean) locates the start and end of the block to copy. When copying reaches back to the initial 210, several terms appear at the same depth. `copies` in [SpireStage](SpireStage.lean) handles this case.

Reading the columns of the present endpoint directly produces an inner psi_1(psi_2(W_3)), violating condition 3. [triple_pre](SpireTriple.lean) uses [Levels.normal](LevelNormal.lean) to normalize it to psi_1(W_3). The general theorem then applies to the expansions.

## Remaining range

By [spire_partition](SpireCut.lean), the remaining part of [First](OmegaPartition.md) lies strictly above Q 210 320 430 and extends through 000 111 210 310. A proof covering everything below SRO also needs the higher intervals.
