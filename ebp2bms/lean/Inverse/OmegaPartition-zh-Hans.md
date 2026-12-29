[← Back](../README.md) | [Chinese (Simplified)](OmegaPartition-zh-Hans.md) | [Chinese (Traditional)](OmegaPartition-zh-Hant.md) | [English](OmegaPartition.md) | [Japanese](OmegaPartition-ja.md) | [Korean](OmegaPartition-ko.md)

# 直至下标 omega+1 的区间

[按下标转换](Index-zh-Hans.md) | [直至下标 epsilon_0 的区间](Shield-zh-Hans.md) | [全域的剩余命题](Width-zh-Hans.md)

令 w 为 omega，W_i = psi_i(0)，U(x) = psi_w(x)。U^m 表示迭代 m 次。
比较矩阵时使用标准矩阵的字典序。由第一个分量确定父子关系。

## 无条件得到的上界

记在 000 111 后依次排列 (2,1,0) 至 (m+1,1,0) 所得的矩阵为 B(m)。设 m >= 1。
在下表每行中，标准矩阵 M 小于左侧上端点，等价于 M 自身及其所有展开结果的 ytosk 值都小于右侧上端点。上端点矩阵本身的值等于右侧的值。

| 矩阵上端点 | 项上端点 | 证明 |
|---|---|---|
| B(m) | P(m) = psi_0(U^m(W_1)) | [separates](OmegaSeparation.lean) |
| B(m) 111 | T(w,m) = psi_0(U^(m+1)(0)) | [inside_tag](OmegaIntervals.lean) |
| 000 111 210 320 | A(w+1) = psi_0(W_(w+1)) | [inside_wall](OmegaIntervals.lean) |

B(m) 是最后一行的矩阵以复制次数 m 展开的结果。其间还有 B(m) 111，满足 P(m) < T(w,m) < P(m+1)。

### 列的条件

给每列 i 分配从 0 到 m 的标签 f(i)。将存在满足以下条件的分配方式记为 Fits m。

- 若第三个分量为 1，则要求 f(i) > 0。
- 若 f(i) = 1，则所有子列的第二个分量都必须为 0。
- 若 f(i) > 0 且子列 j 的第二个分量不小于父列的第二个分量，则要求父子列的第二个分量相等，子列第三个分量为 0，且 0 < f(j) < f(i)。

[fits_iff](OmegaLayers.lean) 表明 Fits m 等价于小于 B(m)。存在某个 m 使 Fits m 成立等价于小于 A(w+1) 的像。
[short_iff](OmegaShort.lean) 表明，在 Fits (m+1) 的条件上加上“标签为 1 的列的第三个分量为 0 且无升级”，就等价于小于 B(m) 111。

在此范围内，由 [subscript](OmegaIndices.lean)，若某列的第三个分量为 1 或有升级，则其 v 为 w，否则为第二个分量。从 v 为 w 的列走到 v 为 w 的子列时标签必然减小。有限下标的标准化可能使项从参数内部移出。[Below.fold 和 upper_fold](OmegaBound.lean) 也涵盖这种情形，给出了上界。

根据 [omega_column](OmegaFold.lean)，下标为 w 的列的值等于将子列的值从左到右依次用 sumN 相加再应用 U 的结果。进一步地，该列的值是标准项当且仅当和是标准项。
[subscripts_sorted](OmegaSiblings.lean) 表明，具有相同父列的各列的 v 从左至右非增。两者均未假设秩保持性。

## 证明秩保持性尚需完成的工作

[partition](OmegaPartition.lean) 证明，在 A(w+1) 的像以下所有矩阵上完成证明等价于在以下各区间上证明 [Bridge](OmegaBridge.lean)。

| 区间 | 矩阵的上下端点 | 项的上下端点 |
|---|---|---|
| First | 从 [D](Grove-zh-Hans.md) 到 B(2) | 从 [c](Grove-zh-Hans.md) 到 P(2) |
| Left n | 从 B(n+2) 到 B(n+2) 111 | 从 P(n+2) 到 T(w,n+2) |
| Right n | 从 B(n+2) 111 到 B(n+3) | 从 T(w,n+2) 到 P(n+3) |

n 非负。Bridge 的内容如下。

> 设矩阵 M 为区间内不含两端的标准矩阵，a 为区间内不含下端点、含上端点且满足 [critical](Width-zh-Hans.md) 的可数标准项。若 a 的所有超过下端点的基本序列项都能表示为大于矩阵下端点且小于 M 的矩阵的值，则 a 也能表示为大于矩阵下端点且不超过 M 的矩阵的值。

此条件可在各区间内部检验，不使用序数。条件本身尚待证明。若对所有区间均成立，则由 [rank_at 和 tower_at](OmegaPartition.lean) 可推出原转换在下标 w+1 处的秩保持性以及在所有 T(w,m) 处的秩保持性。

根据 [arch_partition](ArchCut.lean)，First 等价于把下端点提高至 [000 111 210 200 200](Arch-zh-Hans.md) 及其值 psi_0(U(W_w+2)) 后的 BeyondArch。
