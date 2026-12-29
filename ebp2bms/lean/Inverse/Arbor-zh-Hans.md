[← Back](../README.md) | [Chinese (Simplified)](Arbor-zh-Hans.md) | [Chinese (Traditional)](Arbor-zh-Hant.md) | [English](Arbor.md) | [Japanese](Arbor-ja.md) | [Korean](Arbor-ko.md)

# 直至 000 111 210 210 110 221 320 的秩保持性

[上一区间](Arch-zh-Hans.md) | [本次解决的条件](Canopy-zh-Hans.md) | [整个区间的定理](ArborFinal.lean) | [下一区间](OmegaPartition-zh-Hans.md)

[Canopy](Canopy-zh-Hans.md) 中最后剩余的条件 `Tails` 已在 [ArborTop.lean](ArborTop.lean) 中证明。
因此，下表每一行都给出了不超过左侧矩阵的**所有标准矩阵**与不超过右侧项的**所有可数标准项**之间的对应。
令 w 为 omega，W_i = psi_i(0)，U(x) = psi_w(x)。

| 矩阵上端点 | 项上端点 | 证明 |
|---|---|---|
| 000 111 210 200 200 | psi_0(U(W_w + 2)) | [ArchCut](ArchCut.lean) |
| 000 111 210 210 | psi_0(U(W_w + W_1)) | [ArborCut](ArborCut.lean) |
| 000 111 210 210 110 221 320 | psi_0(U(W_w + W_1) + psi_1(U(W_2))) | [ArborFinal](ArborFinal.lean) |

## 转换与秩

在 Lean 中导入 `Inverse.ArborFinal`，使用 `Ytosk.Inverse.Canopy.Larger`。
以下内容均在 [ArborFinal.lean](ArborFinal.lean) 中。不使用全域假设 `Desc3` 和 `EvalCof`。

| 名称 | 内容 |
|---|---|
| `formula`、`run_top` | 上端点的项表达式及其转换结果 |
| `segment_domain`、`run_iff` | 区间逆映射 `segment.run?` 的定义域及用 ytosk 的 `Val` 刻画输出 |
| `rank_all` | 每个矩阵的求值结果都是标准项，其序数等于矩阵本身的秩 |
| `rank_val` | 将转换结果嵌入 googology-lean 的 `bmsAllL 2` 后的秩等于输入的 `Term.val` |
| `succeeds`、`search_iff` | 从 SRO 开始的 `search` 在搜索次数充分多时成功，并与区间逆映射一致 |
| `locate_iff_rank` | 前缀搜索 `Locate.run` 返回候选矩阵等价于秩相等。只需输入或候选至少一者在区间内 |
| `cofinal` | 对输出矩阵的任一单步展开结果，可选择输入的一个单步展开结果，从其转换结果经有限次展开到达矩阵侧的展开结果。允许零次 |
| `onto` | 区间内每个标准矩阵在前缀搜索下都有原像 |

这里没有断言相同编号的单步展开总是一致。在[最后一个参数变为 1 的例子](CanopyExact.lean)中，求值结果位于基本序列的两个相邻项之间。
对于上次的和的直接转换 `Canopy.run?`，也已在 [direct_rank 和 direct_locate](ArborCut.lean) 中证明其保持秩并与前缀搜索一致。处理整个区间的入口为 `Canopy.Larger.segment.run?`。

## Tails 的证明

设每个 M_i 都是非空标准矩阵，已给出展开树的证明和值 x_i。lift2 表示给所有列的第一个分量加 2。

    P = 000 (111 210 lift2(M_1)) ... (111 210 lift2(M_k))
    A = U(W_w + x_1) + ... + U(W_w + x_k)

设 psi_0(A) 是标准项，令 R = U(W_w)。当 n >= 0 时，以下两行的差异至关重要。

| 矩阵 | ytosk 的值 |
|---|---|
| P (111 210)^(n+1) | psi_0(A + R*n + U(W_1)) |
| P (111 210)^(n+1) 111 | psi_0(A + R*(n+1)) |

末尾的 111 改变了紧邻其前的 210 的贡献。利用这一点，即使块的内容消失，也能构造对应于基本序列的矩阵。
先前的 [Arch](Arch-zh-Hans.md) 处理了 M_i 都为 000 的情形。

1. 在 [ArborBase](ArborBase.lean) 和 [ArborPath](ArborPath.lean) 中，将前置部分推广到任意块序列，证明了复制和列求值的相关结论。
2. [ArborFocus](ArborFocus.lean) 的 `blocks_end` 根据最后一个 M_i 是后继数还是极限数分类讨论。后继数且内容消失时使用上表第二行。极限数时使用 M_i 自身的基本序列。[ArborResolve](ArborResolve.lean) 将这些结论应用于内部展开。
3. 在 [ArborRows](ArborRows.lean) 和 [ArborDiagonal](ArborDiagonal.lean) 中，从直至 P 的证明构造了直至在 P 后拼接任意正数次 111 210 所得矩阵的证明。
4. [ArborTop](ArborTop.lean) 的 `complete` 沿矩阵的可达关系使用良基归纳法。由于 P 小于加上尾部的矩阵，上一项所需的 P 的证明来自归纳假设。由此推出 `Tails`。
5. [ArborNext](ArborNext.lean) 的 `large_solved` 处理在满足条件的较大前置部分之后追加 110 221 320 的情形。将其应用于 000 111 210 210，推广至最后一行。

## 剩余区间

由 [arbor_partition](ArborFinal.lean)，将 [OmegaPartition](OmegaPartition-zh-Hans.md) 第一个区间中的剩余部分缩小至以下范围。

    大于 000 111 210 210 110 221 320
    不超过 000 111 210 310

该上端点的值为 psi_0(U(U(W_1)))。其上的区间也有待处理，小于 SRO 的全域上的秩保持性尚未证明。
