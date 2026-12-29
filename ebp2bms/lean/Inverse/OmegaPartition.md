[← Back](../README.md) | [Chinese (Simplified)](OmegaPartition-zh-Hans.md) | [Chinese (Traditional)](OmegaPartition-zh-Hant.md) | [English](OmegaPartition.md) | [Japanese](OmegaPartition-ja.md) | [Korean](OmegaPartition-ko.md)

# Intervals through subscript omega+1

[Conversion by subscript](Index.md) | [Intervals through subscript epsilon_0](Shield.md) | [Remaining global statement](Width.md)

Write w for omega, W_i = psi_i(0) and U(x) = psi_w(x). U^m denotes m iterations.
Use lexicographic order on standard matrices and the first component to define parents and children.

## Unconditional upper bounds

For m >= 1, define B(m) by appending the columns from (2,1,0) through (m+1,1,0) in order to 000 111.
In each row below, a standard matrix M lies strictly below the left endpoint exactly when the Ytosk values of all its expansions, including M itself, lie strictly below the right endpoint. The endpoint matrix itself takes the value on the right.

| Matrix upper bound | Term upper bound | Proof |
|---|---|---|
| B(m) | P(m) = psi_0(U^m(W_1)) | [separates](OmegaSeparation.lean) |
| B(m) 111 | T(w,m) = psi_0(U^(m+1)(0)) | [inside_tag](OmegaIntervals.lean) |
| 000 111 210 320 | A(w+1) = psi_0(W_(w+1)) | [inside_wall](OmegaIntervals.lean) |

Expanding the matrix in the bottom row with m copies gives B(m). The intermediate matrix B(m) 111 gives P(m) < T(w,m) < P(m+1).

### Column conditions

Assign each column i a label f(i) between 0 and m inclusive. Write Fits m for existence of a labeling satisfying these conditions.

- If the third entry is 1, then f(i) > 0.
- If f(i) = 1, every child has second entry 0.
- If f(i) > 0 and a child j has second entry at least its parent's, these entries must coincide, the child's third entry must be 0 and 0 < f(j) < f(i).

By [fits_iff](OmegaLayers.lean), Fits m is equivalent to being below B(m). Existence of some m satisfying Fits m is equivalent to being below the image of A(w+1).
By [short_iff](OmegaShort.lean), being below B(m) 111 is equivalent to Fits (m+1) together with the requirement that columns labeled 1 have third entry 0 and no upgrade.

In this range, by [subscript](OmegaIndices.lean), v for each column is w if its third entry is 1 or it has an upgrade, and otherwise equals its second entry. From a w column to a w child the label strictly decreases. Normalization at a finite subscript may expose terms from inside the argument. Theorems [Below.fold and upper_fold](OmegaBound.lean) cover this case in the upper bound.

By [omega_column](OmegaFold.lean) a column of subscript w has value U applied to the sumN sum of the child values from left to right. The value is standard exactly when the sum is standard.
[subscripts_sorted](OmegaSiblings.lean) proves that v is nonincreasing from left to right among siblings. Neither result assumes rank preservation.

## Remaining proofs for rank preservation

By [partition](OmegaPartition.lean), completing the proof for all matrices below the image of A(w+1) is equivalent to establishing [Bridge](OmegaBridge.lean) in each of these intervals.

| Interval | Matrix endpoints | Term endpoints |
|---|---|---|
| First | [D](Grove.md) to B(2) | [c](Grove.md) to P(2) |
| Left n | B(n+2) to B(n+2) 111 | P(n+2) to T(w,n+2) |
| Right n | B(n+2) 111 to B(n+3) | T(w,n+2) to P(n+3) |

Here n >= 0. Bridge states the following.

> Let M be a standard matrix strictly between the matrix endpoints and a a countable standard term satisfying [critical](Width.md), strictly above the lower term endpoint and at most the upper one. Suppose every fundamental sequence term of a above the lower endpoint occurs as the value of a matrix strictly between the lower matrix endpoint and M. Then a also occurs as the value of a matrix above that lower endpoint and at most M.

This condition can be checked within each interval without ordinals. Its proof remains open here. If it holds in every interval, [rank_at and tower_at](OmegaPartition.lean) yield rank preservation for the original conversion at subscript w+1 and for every T(w,m).

By [arch_partition](ArchCut.lean), First is equivalent to BeyondArch, with lower endpoints raised to [000 111 210 200 200](Arch.md) and its value psi_0(U(W_w+2)).
