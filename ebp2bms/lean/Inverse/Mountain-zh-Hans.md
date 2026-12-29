[← Back](../README.md) | [Chinese (Simplified)](Mountain-zh-Hans.md) | [Chinese (Traditional)](Mountain-zh-Hant.md) | [English](Mountain.md) | [Japanese](Mountain-ja.md) | [Korean](Mountain-ko.md)

# 第三个分量为 1 的列连续出现的情形

[证明思路](../../../rank.md) | [上一区间](Normal-zh-Hans.md) | [计算实例](ParadeExamples.lean)

设 w 为最小的无穷序数，W_a = psi_a(0)。P 表示 (000)(111)。
对从 0 到下列各上端点（含两端）的区间，逆映射、秩的一致性、共尾性和搜索的正确性都已在 Lean 中证明。
不假设全域的下降性或共尾性。

| 上端点 | 矩阵 | 逆映射 |
|---|---|---|
| psi_0(W_w + W_2) | P (110)(221)(220) | [Badge.segment](BadgeCut.lean) |
| psi_0(W_w + W_w) | P (111) | [Mountain.segment](MountainCut.lean) |
| psi_0(psi_w(1)) | P (200) | [Parade.segment](ParadeCut.lean) |

[ParadeCut.lean](ParadeCut.lean) 的 run_iff 用 ytosk 的 Val 刻画计算结果。
rank_val 表明 googology-lean 的 bmsAllL 2 的秩等于 Term.val。
search_iff 表明从 SRO 出发的搜索只要次数充分多就得到相同结果。

## 展开末尾的标记

记 (000) 后接 k 个 (111) 所得的矩阵为 M(k)。P (200) 的第 k 次展开即为 M(k)。
[Parade.run_line](ParadeCut.lean) 对任意自然数 k 证明 psi_0(W_w * k) 的原像为 M(k)。
k = 0 时为 (000)。

例如，以复制次数 3 展开 M(3) 得到以下矩阵。

```text
(000)(111)(111) (110)(221)(221) (220)(331)(331)
```

[Tags.lean](Tags.lean) 处理有限下标父列正下方的 (221)、(331) 等标记。
相同深度处排列的 k 个标记的贡献为 W_w * k。
[Flights.lean](Flights.lean) 的 expand_band 计算父列与标记的复制，trail_run 跟踪其规范化过程。
上例的值为 psi_0(W_w * 2 + psi_2(W_w * 2))。

## 与基本序列的比较

展开最后一个标记不一定得到对应项的基本序列本身。
考虑在上例中删去末尾两个 (331) 所得的以下矩阵。

```text
(000)(111)(111) (110)(221)(221) (220)
```

此矩阵的值为 psi_0(W_w * 2 + W_2)，与 M(3) 对应项的基本序列的第 2 项相同。
在矩阵侧，它以复制次数为 2 的展开为前缀，且是复制次数为 3 的展开的前缀。

[MountainWall.lean](MountainWall.lean) 的 between_trail 和 trail_piece 对一般的深度与复制次数构造这一中间矩阵。
Wall.up 表明经过父列处的规范化后仍保持与基本序列的对应。
[MountainRoot.lean](MountainRoot.lean) 的 Wall.solve 利用中间矩阵在矩阵侧和项侧都证明了共尾性。
因此中间的所有标准矩阵也可用归纳法处理。

全域证明中的剩余情形汇总于 [Gaps.complete_above_parade](ParadeGaps.lean)。
