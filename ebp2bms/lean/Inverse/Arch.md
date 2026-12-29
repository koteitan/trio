[← Back](../README.md) | [Chinese (Simplified)](Arch-zh-Hans.md) | [Chinese (Traditional)](Arch-zh-Hant.md) | [English](Arch.md) | [Japanese](Arch-ja.md) | [Korean](Arch-ko.md)

# Inverse and rank preservation through 000 111 210 200 200

[Previous interval](Grove.md) | [Intervals left through subscript omega+1](OmegaPartition.md) | [Lean theorems](ArchCut.lean)

Write w for omega, W_i = psi_i(0) and U(x) = psi_w(x).
The upper endpoints are the following matrix and term.

    M = 000 111 210 200 200
    C = psi_0(U(W_w + 2))

By [Arch.run_iff](ArchCut.lean) the interval inverse segment.run? agrees with Ytosk's Val on all standard matrices up to M and all countable standard terms up to C.
In the same file rank_val identifies the bmsAllL 2 rank of the output matrix with Term.val of the input term.
By locate_iff_rank, if the input term is at most C or the candidate matrix is at most M, prefix search from SRO returns that matrix exactly when ranks agree.

## Expanding the upper endpoint twice

    t = U(W_w + 1)
    R = U(W_w)
    L(h,m) = 000 (111 210 200)^h (111 210)^m

Here ^h means h repetitions of a group of columns.
By [child and descend](ArchLine.lean), M[h] = L(h,0) and L(h+1,0)[m] = L(h,m).
[ArchTop](ArchTop.lean) proves the following correspondence for h >= 1 and m >= 0.

| Matrix | Ytosk value | Theorem |
|---|---|---|
| L(h,0) | psi_0(t*h) | triples_tree |
| L(h,m+1) | psi_0(t*h + R*m + U(W_1)) | line_tree |
| L(h,m+1) 111 | psi_0(t*h + R*(m+1)) | tail_tree |

For h = 0 the last two rows were treated in [FanTop](FanTop.lean).
The effect of a final 111 depends on the preceding column. In L(h,0) it adds W_w to the sum. In L(h,m+1) it upgrades the preceding 210, changing U(W_1) to R. The final 111 itself contributes nothing to the sum.
[seedArg](ArchDiagonal.lean) uses this distinction to specify the initial fundamental sequence term corresponding to expansion of 210.

By [arch_partition](ArchCut.lean) we can raise the lower endpoint of the first remaining interval below A(w+1) to M. The general case above M remains open at this stage.
