[← Back](../README.md) | [Chinese (Simplified)](Levels-zh-Hans.md) | [Chinese (Traditional)](Levels-zh-Hant.md) | [English](Levels.md) | [Japanese](Levels-ja.md) | [Korean](Levels-ko.md)

# 有限下标的嵌套与秩保持性

[首次分支](Branches-zh-Hans.md) | [秩的定义](../../../rank.md) | [Lean 示例](RidgeExamples.lean)

这里 W_a = psi_a(0)，w 为最小的无穷序数，P = (000)(111)。
将改变末尾参数 x 得到的项记为 V(x) = psi_0(W_w + psi_1(x))。

## 已证明逆映射的区间

| 上端点 | 矩阵 | 逆映射 |
|---|---|---|
| V(W_1) | P (110)(210) | [Low.segment](LowCut.lean) |
| V(W_2) | P (110)(220) | [Woods.segment](WoodCut.lean) |
| V(W_3) | P (110)(220)(330) | [Levels.segment](LevelCut.lean) |

对每一行从 0 到上端点（含）的整个区间，都已证明到标准矩阵的双射性、共尾性和秩保持性。
单射性使用 ytosk 从矩阵求值的唯一性。满射性与秩保持性使用各点之下的下降性与共尾性。
矩阵的秩为 googology-lean 的 bmsAllL 2 的秩。未假设全域的 Desc3 或 EvalCof。
单步展开的保持性与可交换性存在[反例](../README-zh-Hans.md)。

利用 [LevelCut.lean](LevelCut.lean) 的 Levels.run_iff 和 Levels.run_iff_rank，
既可通过求值关系也可通过秩判定区间内 segment.run? 是否返回 M。
由 Levels.search_iff，从 SRO 开始的搜索也会在有限预算下返回同一矩阵。
在区间外，segment.run? 返回 none 并不能说明该处是否存在对应。

## 从矩阵读回项

[Woods.lean](Woods.lean) 处理下标 1，[Levels.lean](Levels.lean) 处理任意正有限下标。
按以下规则构造 Word(d,M,t)。shift 使每一列的第一个分量增加 d。

- 若已证明矩阵 A 及其所有展开结果的求值正确，且 A 的值为 x，则 Word(d,shift(d,A),x)。
- 若 Word(d+1,L,x) 和 Word(d,R,y) 成立且 i > 0，则 Word(d,(d,i,0) ++ L ++ R,psi_i(x) + y)。

[LevelPath.lean](LevelPath.lean) 的 read 在更大的矩阵中读取这一组列。
第一行的父列决定子列的范围。沿第二行的父列方向，值恰减 1，
因此第三个分量为 0 且未发生下标变更的位置的下标为 i。

根据 [LevelResolve.lean](LevelResolve.lean) 的 correct，
若有 Word(1,M,t) 且 P ++ M 和 psi_0(W_w + t) 均为标准形，则 P ++ M 的值和秩都与该项一致。
一般形式中可将 P 替换为满足 Graft.Seed 条件的矩阵。
[LevelRange.lean](LevelRange.lean) 的 exhaust 表明，大于 P 且不超过这种形式的矩阵的单根标准矩阵可用相同规则表示。

## 复制起点与基本序列

在 [LevelSpan.lean](LevelSpan.lean) 中，当末列为 (d,r+2,0) 时，
将从第二行的父列 (k,r+1,0) 到末列之前的部分记为 C，其前的部分记为 B。
将项中对应于 C 的部分记为 H。这是以末尾为变量的一元表达式。

- 矩阵的 n 副本展开是在 B 后接 n 个 C。第 j 个副本从 j = 0 起算，给第一个分量加 j*(d-k)。
- 每个副本应用一次 H。Span.iterate 表明 n 个副本表示 H^n(0)。
- 根据 Span.diagonal，H(W_(r+2)) 的基本序列的第 n 项为 H^(n+1)(0)。
  外层表达式保持这一基本序列。零副本小于一个副本，故从一个副本起的共尾性就足够了。

## 需要标准化的点

直接读取 P (110)(220)(330) 时会出现 psi_1(psi_2(W_3))。
这一部分不是标准形，ytosk 的 sf 将其改为 psi_1(W_3)。
[LevelNormal.lean](LevelNormal.lean) 的 not_ot 和 normal 检验这两个事实。
在该点，下标偏差消失，包括 n = 0 在内，展开的值都等于 V(W_3) 的基本序列的第 n 项。

[Staircase.lean](Staircase.lean) 的 erase 和 flight_read
将消去这一多余下标的计算推广至任意长度。
在 [Ridge.lean](Ridge.lean) 和 [RidgePath.lean](RidgePath.lean) 中证明了以下命题。

```text
Q       = P (110)(221)
eval(Q) = V(W_w)
Q[n]    = P (110)(220)...(n,n,0)
eval(Q[n]) = V(W_n) = fs(V(W_w),n)   (n >= 2)
```

Q[0] 为 P，Q[1] 为 P (110)。对所有 n，求值结果均下降，且各展开结果共尾。
从 SRO 出发的搜索也可到达 Q 和 Q[n]。Ridge.pass 在 Q 处证明 Criterion.Test。
为得到 Q 的秩保持性，还需对这些展开结果下方的区间作证明。

[LevelGaps.lean](LevelGaps.lean) 的 complete_of_later 对一般前缀
将剩余情形缩小到直至长度至少为 4 的阶梯的区间、从 (110)(221) 开始的分支及紧跟 pack 的 (111)、(200)、(210)。
