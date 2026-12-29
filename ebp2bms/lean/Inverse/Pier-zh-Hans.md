[← Back](../README.md) | [Chinese (Simplified)](Pier-zh-Hans.md) | [Chinese (Traditional)](Pier-zh-Hant.md) | [English](Pier.md) | [Japanese](Pier-ja.md) | [Korean](Pier-ko.md)

# 包含 (000)(111)(210) 的区间

[秩的证明](../../../rank.md) | [上一区间](Mountain-zh-Hans.md) | [计算实例](PierExamples.lean)

设 W_a = psi_a(0)，b = psi_w(W_1)，P = (000)(111)(210)。
对以下两个区间（含两端），在 Lean 中证明了逆转换与秩保持性。

| 区间 | 上端点的原像 | 逆转换 |
|---|---|---|
| 从 0 到 psi_0(b) | P | [Beacon.segment.run?](BeaconCut.lean) |
| 从 0 到 psi_0(b + psi_1(b)) | P (110)(221)(310) | [PierCut.segment.run?](PierCut.lean) |

对这两个区间，run_iff 给出与 ytosk 的 Val 的等价性，rank_val 给出 googology-lean 的 bmsAllL 2 的秩与 Term.val 的一致性，search_iff 给出与从 SRO 开始的搜索的等价性。这些定理均不假设区间外的下降性或共尾性。

## 展开末尾的 (210)

设 t(0) = 0，t(n+1) = psi_0(psi_w(t(n)))。
[Beacon.run_tower](BeaconCut.lean) 表明 t(n) 的原像为 P 的第 n 次展开。

| n | P 的第 n 次展开 |
|---|---|
| 0 | 空矩阵 |
| 1 | (000)(111) |
| 2 | (000)(111)(200)(311) |
| 3 | (000)(111)(200)(311)(400)(511) |

[Beacon.step](Beacon.lean) 将由该表一行构造下一行的操作一般化。
将上一行所有列的第一个分量加 2，在开头放置 (000)(111)。
在项的一侧，psi_0(b) 的基本序列的第 n 项为 t(n+1)。
因此，展开编号和基本序列编号相差 1。

## 前面还有其他矩阵的情形

在 [PierTree.lean](PierTree.lean) 中，将 P 替换为满足 [Pier.Start](Pier.lean) 的任意前缀。
[Gaps.High.pier](PierGaps.lean) 将此结论应用到以 (000)(111)(211) 开始的 High 的所有前缀。

对于全域，仍余 [Gaps.complete_above_pier](PierGaps.lean) 的三个假设。
特别地，展开末尾的 (110)(221)(320) 时，会像 (110)(221)(310)(421) 那样在标记下方再次出现标记。此时不能直接使用上表的递推式。
