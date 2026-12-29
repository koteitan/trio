[← Back](../README.md) | [Chinese (Simplified)](Arch-zh-Hans.md) | [Chinese (Traditional)](Arch-zh-Hant.md) | [English](Arch.md) | [Japanese](Arch-ja.md) | [Korean](Arch-ko.md)

# 直至 000 111 210 200 200 的逆映射与秩保持性

[上一区间](Grove-zh-Hans.md) | [直至下标 omega+1 的剩余区间](OmegaPartition-zh-Hans.md) | [Lean 定理](ArchCut.lean)

记 w 为 omega，W_i = psi_i(0)，U(x) = psi_w(x)。
上端点为以下矩阵和项。

    M = 000 111 210 200 200
    C = psi_0(U(W_w + 2))

[Arch.run_iff](ArchCut.lean) 表明，在不超过 M 的全部标准矩阵与不超过 C 的全部可数标准项之间，区间逆映射 segment.run? 与 ytosk 的 Val 一致。
同一文件中的 rank_val 证明，输出矩阵按 bmsAllL 2 计算的秩等于输入项的 Term.val。
locate_iff_rank 表明，若输入项不超过 C 或候选矩阵不超过 M，则从 SRO 出发的前缀搜索返回该矩阵等价于秩相等。

## 将上端点展开两次

    t = U(W_w + 1)
    R = U(W_w)
    L(h,m) = 000 (111 210 200)^h (111 210)^m

这里 ^h 表示将一组列重复排列 h 次。
由 [child 和 descend](ArchLine.lean) 可得 M[h] = L(h,0)，L(h+1,0)[m] = L(h,m)。
[ArchTop](ArchTop.lean) 证明了以下对应。设 h >= 1，m >= 0。

| 矩阵 | ytosk 的值 | 定理 |
|---|---|---|
| L(h,0) | psi_0(t*h) | triples_tree |
| L(h,m+1) | psi_0(t*h + R*m + U(W_1)) | line_tree |
| L(h,m+1) 111 | psi_0(t*h + R*(m+1)) | tail_tree |

h = 0 时的下面两行在 [FanTop](FanTop.lean) 中处理。
末尾的 111 的作用取决于紧邻其前的列。对于 L(h,0)，W_w 计入和中。对于 L(h,m+1)，紧邻其前的 210 被升级，使 U(W_1) 变为 R，末尾的 111 本身不计入和中。
[seedArg](ArchDiagonal.lean) 利用这一区别确定与 210 的展开相对应的基本序列的首项。

由 [arch_partition](ArchCut.lean) 可将小于 A(w+1) 部分的证明中首个剩余区间的下端点提高到 M。大于 M 的一般情形尚未证明。
