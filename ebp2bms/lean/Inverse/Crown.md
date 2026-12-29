[← Back](../README.md) | [Chinese (Simplified)](Crown-zh-Hans.md) | [Chinese (Traditional)](Crown-zh-Hant.md) | [English](Crown.md) | [Japanese](Crown-ja.md) | [Korean](Crown-ko.md)

# Rank preservation through Q 210 321 310 420 530

[Previous interval](Spire.md) | [Rank and inverse](CrownCut.lean) | [Global partition](OmegaPartition.md)

Three digits denote one column. We retain the previous abbreviations.

    Q = 000 111 210 210 110 221 320 300 411 510 510
    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    V(x) = psi_0(A + psi_1(B + x))

| Upper endpoint | Value |
|---|---|
| Q 210 320 430 (previous) | V(psi_1(W_3)) |
| Q 210 321 | V(psi_1(W_w)) |
| Q 210 321 310 420 530 | V(psi_1(W_w + psi_1(W_3))) |

Rank preservation now holds for **every standard matrix** through the last row. In Lean import `Inverse.CrownCut` and use the theorems in `Ytosk.Inverse.Crown.Bound`.

- `rank_all` identifies matrix rank with the ordinal denoted by its value.
- `search_iff` shows that for countable standard terms up to the endpoint value, search from SRO and the interval inverse return the same matrix.
- `locate_iff_rank` relates success of prefix search to equality of ranks. `onto` and `cofinal` give surjectivity and cofinality on this interval.
- By `extends_segment`, matrices returned by the previous inverse remain unchanged.

## Fundamental sequence of Q 210 321

Set G = Q 210 321. By [expand_limit](CrownGeneral.lean), G[n] appends (2+j,1+j,0) to Q for j from 0 to n-1 in order.

| n | G[n] | evaluate(G[n]) | evaluate(G)[n] |
|---|---|---|---|
| 0 | Q | V(0) | V(psi_1(1)) |
| 1 | Q 210 | V(W_1) | V(psi_1(W_1)) |
| 2 | Q 210 320 | V(psi_1(W_2)) | V(psi_1(W_2)) |
| 3 | Q 210 320 430 | V(psi_1(W_3)) | V(psi_1(W_3)) |
| 4 | Q 210 320 430 540 | V(psi_1(W_4)) | V(psi_1(W_4)) |

[exact_indices](CrownLimit.lean) shows that the two sides agree exactly for n >= 2. For rank we use expansion n+2. Even after dropping the first two entries, every fundamental sequence term has an expansion above or equal to it.

Now set H = G 310 420 530. Then H[n] appends n columns (4+j,2,0) to G 310. Here [Upper.step_eval](CrownUpper.lean) proves agreement at every n starting at 0.

## Scope of normalization

Previously we read the tree of positive finite subscripts under Q 210 directly as a term and assumed it was standard. For example, Q 210 320 430 required a separate proof reducing psi_1(psi_2(W_3)) to psi_1(W_3).

We can now apply [forest_rank](CrownCut.lean) when Q 210 M is a standard matrix, `Normal.Body (Levels.idx 0) 3 M x` holds and V(psi_1(x)) is standard. Body records normalization inside the tree. The theorem [normalized](CrownGeneral.lean) uses well-founded induction on the normalized argument x. At each stage six cases for the tail reduce the problem to results including [copying and diagonalization at positive subscripts](CrownActive.lean), [diagonalization at subscript 0](CrownBranch.lean) and [expansion of countable limits](CrownSolve.lean). This covers the staircases in the table at arbitrary lengths.

After 321, [Tail.fill](CrownTail.lean) handles appending a lifted matrix for a countable term already covered. Using this, [extend](CrownStage.lean) extends the result to an appended forest satisfying `Spire.Universal` at depth 3.

## Remaining range

By [crown_partition](CrownCut.lean) the rest of `First` lies above H through 000 111 210 310. The whole domain below SRO also requires proofs for the intervals beyond it.
