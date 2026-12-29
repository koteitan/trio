[← Back](../README.md) | [Chinese (Simplified)](Locate-zh-Hans.md) | [Chinese (Traditional)](Locate-zh-Hant.md) | [English](Locate.md) | [Japanese](Locate-ja.md) | [Korean](Locate-ko.md)

# 逆转换的保证范围

[秩的证明](../../../rank.md) | [秩相等的区间](Fan-zh-Hans.md) | [搜索示例](LocateExamples.lean)

`Locate.run a fuel` 从 SRO 展开，从头逐列读取，比较 ytosk 的值和输入项。若值过大则展开该前缀，若过小则读取下一列。列数不足时将复制次数翻倍。中止搜索不意味着不存在原像。

[LocateTerm.lean](LocateTerm.lean) 的 `Hit a D` 表示搜索返回 D 这一命题。若有候选 D，则根据 [LocateBound.lean](LocateBound.lean)，对列数 n，可在 2n(n+1)^2 次内判定。n 为输出长度。

| 假设 | 已证明的内容 |
|---|---|
| 输入是标准项且搜索成功 | 输出是标准矩阵，ytosk 的 Val 等于输入项。Hit.sound |
| 两次搜索都成功 | 保持并反映可达关系。Hit.reach。秩的大小关系也一致。Hit.compare_rank |
| 所有较小项均搜索成功 | 项的秩 <= 输出的秩。[Hit.lower](LocateCover.lean) |
| 所有较小矩阵都在搜索的像中 | 输出的秩 <= 项的秩。[Hit.upper](LocateCover.lean) |

[accepts](LocateMatrix.lean) 能精确判定除 SRO 外的标准矩阵。
根据 [descent_iff](LocateCut.lean)，对所有标准矩阵从其值往返成功，等价于 ytosk 值的下降性 Desc3。
根据 [total_of_cof](LocateCover.lean)，仅凭 EvalCof 即可推出所有标准项的搜索都成功。

## 全域的剩余问题

[closed_iff](LocateClosed.lean) 表明，全域目标等价于以下命题。对任意 Hit a D，

1. 对 a 的基本序列的每一项 b，存在 E 使得 Hit b E。
2. 对 D 的每个展开结果 E，存在 b 使得 Hit b E。

将两者合称 Closed a D。若均成立，即使对 googology-lean 的实际展开，也能推出多步可达性和共尾性。全域的 Closed 尚未证明。

## 在 SRO 的展开结果上的证明

设 W_x = psi_x(0)，F(k,x) 表示将 W 作用于 x 共 k+1 次再用 psi_0 包裹所得的项。
令 A(k) = SRO[k+1]、B(k,n) = A(k)[n]，方括号表示 ytosk 的展开，包括复制次数 0。
[marker](LocateMarkers.lean) 表明从 A(k) 的值 F(k,W_1) 出发搜索成功。

在 [LocateMarkerSteps.lean](LocateMarkerSteps.lean) 中，将 F(k,W_1) 在 googology-lean 的第 n 个基本序列项算出为对 1 作用 F(k,.) 共 n+1 次所得的项。其原像 I(k,n) 满足

    B(k,n) < I(k,n) < B(k,n+1)

这里 < 表示矩阵秩的大小关系。因此无论选取哪个编号，基本序列的一步和矩阵的一步都不一致。googology-lean 的矩阵侧第 n 次展开为 B(k,n+1)，故介于 I(k,n) 和 I(k,n+1) 之间。Marker.raw_between 给出两侧的可达性，Marker.closed 给出上述两个条件。
