[← Back](../README.md) | [Chinese (Simplified)](Normal-zh-Hans.md) | [Chinese (Traditional)](Normal-zh-Hant.md) | [English](Normal.md) | [Japanese](Normal-ja.md) | [Korean](Normal-ko.md)

# 涉及规范化的有限下标分支与秩保持性

[秩的证明思路](../../../rank.md) | [上一区间](Levels-zh-Hans.md) | [运行示例](NormalExamples.lean)

这里 w 表示最小的无穷序数，W_a 表示 psi_a(0)。
令 P = (000)(111)，V(x) = psi_0(W_w + psi_1(x))。

## 可使用逆映射的区间

| 上端点 | 对应矩阵 | 逆映射 |
|---|---|---|
| V(W_3 + W_1) | P (110)(220)(330)(210) | [After.segment](AfterCut.lean) |
| V(W_w) | P (110)(221) | [Ridge.segment](RidgeCut.lean) |

对从 0 起且包含两端的区间，已在 Lean 中证明到标准矩阵的双射性、秩保持性、共尾性及从 SRO 出发搜索的正确性。
使用了 ytosk 的 Val 与 googology-lean 的 bmsAllL 2。
未假设全域下降性或共尾性。单步展开保持性和可交换性有[反例](../README-zh-Hans.md)。

下表汇总 [RidgeCut.lean](RidgeCut.lean) 中可用的主要定理。

| 定理 | 内容 |
|---|---|
| Ridge.run_iff | 通过标准性、与上端点的字典序比较及 Val 刻画逆映射返回矩阵的条件 |
| Ridge.rank_val | 转换结果的 bmsAllL 2 的秩等于转换前的 Term.val |
| Ridge.run_iff_rank | 只要项与矩阵中至少一个在区间内，就能以秩相等判定 |
| Ridge.search_iff | 对区间内的项，带步数预算的搜索成功等价于得到区间逆映射的相应结果 |
| Ridge.run_stairs | V(W_(n+2)) 还原为 P 后接从 (110) 开始长度为 n+2 的阶梯的矩阵 |
| Ridge.run_child | V(对 0 作用 psi_(k+2) 共 n+1 次所得的项) 还原为长度 k+3 的阶梯的第 n+1 次展开 |

## 跟踪规范化的理由

例如在 P (110)(220)(330) 内部，不能直接使用 psi_1(psi_2(W_3))。
ytosk 的 sf 将它变为 psi_1(W_3)。即使只以阶梯长度为参数算出了值，
仍不知道在其下任意分支中这一处理是否正确。

[NormalFrame.lean](NormalFrame.lean) 的 Run 在每个节点保存两个值。
x 是规范化后的子列贡献依次相加所得的和，b 是用父列下标 a 计算 spArg a 0 x 的结果。
根据 Run.read 和 [RecordSum.lean](RecordSum.lean)，即使在更大的矩阵中
读取同一子树，子列的贡献也分别与 x 的各项相同。Frame 保存追加最右子列前后的顺序与规范形条件。
在 [NormalFocus.lean](NormalFocus.lean) 中，利用标准矩阵的父列条件，对最右节点发生的展开进行分类。

## 证明流程

1. 当末列具有正有限下标时，回溯到行 1 的父列。
   在 [NormalBranch.lean](NormalBranch.lean) 的 Branch.drop 中，将删除最后一列后得到的值与基本序列的首项比较。
   在 [NormalCopies.lean](NormalCopies.lean) 中，以此为起点，边平移边复制同一分支。
   [NormalSpan.lean](NormalSpan.lean) 表明复制起点与 BM4 的父列一致。
2. 规范化消去中间节点时，基本序列的下标可能偏移一位。
   在 [NormalDiagonal.lean](NormalDiagonal.lean) 和 [NormalActive.lean](NormalActive.lean) 中跟踪这一偏移，
   并在 [NormalRoot.lean](NormalRoot.lean) 中证明 n+2 个副本的值小于原值且不小于基本序列的第 n 项。
3. 从矩阵开头复制时，将上一次展开得到的可数矩阵用于下一个副本。
   [NormalZero.lean](NormalZero.lean) 和 [NormalCap.lean](NormalCap.lean) 处理这一情形。
4. 若末尾是可数子树，且为极限情形，则在 [NormalLimit.lean](NormalLimit.lean) 中用子树的基本序列逼近。
   若为后继情形，则在 [NormalRepeat.lean](NormalRepeat.lean) 中连同父列一起复制。
   [NormalSequence.lean](NormalSequence.lean) 从这些共尾序列得出对全部展开结果的结论。
5. [NormalResolve.lean](NormalResolve.lean) 的 resolve 对 BM4 的展开关系使用良基归纳法。
   对于原子矩阵，exhaust 表明这种表示涵盖所有较小的标准矩阵。
   [NormalRidge.lean](NormalRidge.lean) 的 Ridge.tree 和 Ridge.range 使用任意长度的阶梯处理上端点及其下方的区间。

## 与全域结论的差距

[RidgeGaps.lean](RidgeGaps.lean) 的 complete_above_ridge 将全域命题归结为以下两项证明。
这里 P 为满足 Gaps.High 的一般前缀。

- P (110)(221) 之后还有列的情形。
- 紧接 [pack](Branches-zh-Hans.md) 的是 (111)、(200)、(210) 之一的情形。

这并不意味着已在这些分支上证明了所有标准矩阵的秩保持性。
