[← Back](../README.md) | [Chinese (Simplified)](Fan-zh-Hans.md) | [Chinese (Traditional)](Fan-zh-Hant.md) | [English](Fan.md) | [Japanese](Fan-ja.md) | [Korean](Fan-ko.md)

# 直至 (000)(111)(210)(200) 的秩保持性

[上一区间](Pier-zh-Hans.md) | [搜索的正确性](Locate-zh-Hans.md) | [Lean 定理](FanCut.lean)

设 W_x = psi_x(0)，w = omega，U(x) = psi_w(x)。
上端点 M = (000)(111)(210)(200) 的值为 C = psi_0(U(W_w+1))。
对从 0 到 C（含两端）的所有标准项证明了以下命题。

- 由 Fan.run_iff，Fan.segment.run? 的输出与 ytosk 的 Val 在该区间标准矩阵上的取值相对应。
- 由 Fan.rank_val，输出的 bmsAllL 2 的秩与输入的 Term.val 相等。
- 由 Locate.Fan.rank_iff，从 SRO 出发的前缀搜索也可用秩相等刻画。

## 上端点的基本序列

[MarchLine.lean](MarchLine.lean) 计算了 M 的第 n 次展开。P(n) 是在 (000) 后重复 n 次 (111)(210) 所得的矩阵。
设 R = U(W_w)，B = U(W_1)，则

    P(n+1)       的值 = psi_0(R*n+B)
    P(n+1)(111)  的值 = psi_0(R*(n+1))

下行是 C 的基本序列的第 n+1 项，介于上行与 P(n+2) 的值之间。
[FanTop.lean](FanTop.lean) 除了这一序列还处理其下的所有展开结果。

## 可用于区间之外的结果

对任意 k 和 0 < x < C，[encode_run](LocateExponents.lean) 从 x 的和中各项构造 F(k,w^x) 的原像。F 的记法见[搜索说明](Locate-zh-Hans.md)。
[ladder](LocateLimit.lean) 表明，对共尾数为 w 的 x <= C，对应关系还覆盖输入和输出两者的展开结果。区间外的秩相等需另行证明。

[complete_above_fan](FanGaps.lean) 按矩阵形式将全域目标分成三类。已证区间之上的每种情形均尚需证明 Snoc.Ready。
