[← Back](../README.md) | [Chinese (Simplified)](Arch-zh-Hans.md) | [Chinese (Traditional)](Arch-zh-Hant.md) | [English](Arch.md) | [Japanese](Arch-ja.md) | [Korean](Arch-ko.md)

# 直至 000 111 210 200 200 的逆映射與秩保持性

[上一區間](Grove-zh-Hant.md) | [直至下標 omega+1 的剩餘區間](OmegaPartition-zh-Hant.md) | [Lean 定理](ArchCut.lean)

記 w 為 omega，W_i = psi_i(0)，U(x) = psi_w(x)。
上端點為以下矩陣和項。

    M = 000 111 210 200 200
    C = psi_0(U(W_w + 2))

[Arch.run_iff](ArchCut.lean) 表明，在不超過 M 的全部標準矩陣與不超過 C 的全部可數標準項之間，區間逆映射 segment.run? 與 ytosk 的 Val 一致。
同一文件中的 rank_val 證明，輸出矩陣按 bmsAllL 2 計算的秩等於輸入項的 Term.val。
locate_iff_rank 表明，若輸入項不超過 C 或候選矩陣不超過 M，則從 SRO 出發的前綴搜索返回該矩陣等價於秩相等。

## 將上端點展開兩次

    t = U(W_w + 1)
    R = U(W_w)
    L(h,m) = 000 (111 210 200)^h (111 210)^m

這裡 ^h 表示將一組列重復排列 h 次。
由 [child 和 descend](ArchLine.lean) 可得 M[h] = L(h,0)，L(h+1,0)[m] = L(h,m)。
[ArchTop](ArchTop.lean) 證明瞭以下對應。設 h >= 1，m >= 0。

| 矩陣 | ytosk 的值 | 定理 |
|---|---|---|
| L(h,0) | psi_0(t*h) | triples_tree |
| L(h,m+1) | psi_0(t*h + R*m + U(W_1)) | line_tree |
| L(h,m+1) 111 | psi_0(t*h + R*(m+1)) | tail_tree |

h = 0 時的下面兩行在 [FanTop](FanTop.lean) 中處理。
末尾的 111 的作用取決於緊鄰其前的列。對於 L(h,0)，W_w 計入和中。對於 L(h,m+1)，緊鄰其前的 210 被升級，使 U(W_1) 變為 R，末尾的 111 本身不計入和中。
[seedArg](ArchDiagonal.lean) 利用這一區別確定與 210 的展開相對應的基本序列的首項。

由 [arch_partition](ArchCut.lean) 可將小於 A(w+1) 部分的證明中首個剩餘區間的下端點提高到 M。大於 M 的一般情形尚未證明。
