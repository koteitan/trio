[← Back](../README.md) | [Chinese (Simplified)](Shield-zh-Hans.md) | [Chinese (Traditional)](Shield-zh-Hant.md) | [English](Shield.md) | [Japanese](Shield-ja.md) | [Korean](Shield-ko.md)

# 包含原 exbToTrio 的区间上的上界

[下标 omega+1 的区间划分](OmegaPartition-zh-Hans.md) | [按下标转换](Index-zh-Hans.md) | [与全域证明的关系](Width-zh-Hans.md) | [区间定理](IndexLocalize.lean)

设 w 为 omega，W_x = psi_x(0)，A(x) = psi_0(W_x)。googology-lean 原来的转换在 0 < x < epsilon_0 时将 A(x) 转换为标准矩阵。这里考察其输出以及从输出展开任意多次所得的**全部矩阵**。

## 用矩阵判定区间

使用矩阵第一个分量确定的父子关系。若父列和子列的第三个分量都为 1，就给该子列加上标记。给已标记列的所有后代也加上标记。

- 已标记列的子列的第二个分量必须为 0。称这一条件为 Pure。
- 再要求从已标记列沿父子边向下最多可走 n 步。称这一条件为 Layer n。

对标准矩阵，下表的三栏条件在每一行都相互等价。矩阵按字典序比较。把 M 本身也算作展开零次的结果。

| 矩阵的条件 | M 的范围 | 从 M 展开任意次所得矩阵的 ytosk 值 |
|---|---|---|
| Pure | M < 000 111 211 300 410 | 均小于 A(epsilon_0) |
| Layer n | M < 000 111 211 300 400 ... (3+n,0,0) | 均小于 A(u(n+3)) |

u(0) = 0，u(k+1) = w^u(k)。n = 0 时矩阵侧的上端点为 000 111 211 300。上端点本身的值等于右栏的上端点。

- [pure_iff 和 all_original](IndexShield.lean) 刻画 Pure，并表明从原映射的所有输出展开仍保持 Pure。
- [subscript 和 interval_iff](IndexSubscripts.lean) 表明各列下标 v 都是小于 epsilon_0 的标准项，并给出求值结果的上界。已标记列的子列及其后代的第二个分量全为 0，因此经由衔接部分进入 v 的项仅由 0、和、w 的幂组成。
- [layer_iff 和 original_line](IndexLevels.lean) 刻画 Layer n。其上端点等于原 exbToTrio 对 A(u(n+3)) 返回的矩阵。
- [below_index 和 separates](IndexLevelsRank.lean) 表明，若满足 Layer n，则各列的 v 小于 u(n+3)，且求值结果在表中所示范围内。

这些是无条件的上界。尚未证明右栏的所有标准项都恰好作为值出现一次。

## 如何用于秩保持性

在 [Width 的剩余命题](Width-zh-Hans.md)中，将输入项 a 限于小于 A(epsilon_0) 的范围，将矩阵 M 限于 Pure。只需在此范围内证明命题，由 [ranks](IndexLocalize.lean) 即可推出对原来所有正下标的 TrioRankAt。

实现这一限制的是 [candidate_iff](IndexInitial.lean)。在对小于 M 的矩阵已完成证明时，与 M 同秩的项 a 小于 A(epsilon_0) 当且仅当 M 满足 Pure。特别地，若 M 满足 Pure，就可在上表第二行取到使范围包含 M 的有限 n。将 M 的全部展开结果的秩替换为求值结果，可知 M 的秩不超过 A(u(n+3))。

[closure](IndexLocalize.lean) 所证明的等价性针对的是汇集整个区间的求值、下降性与共尾性的 Earlier top。对于仅在原映射的输出点上保持秩，它给出充分条件。由于 x = 0 时原输出为空矩阵，故[扩展映射](Index-zh-Hans.md)仍采用原来的修正。
