[← Back](../README.md) | [Chinese (Simplified)](Branches-zh-Hans.md) | [Chinese (Traditional)](Branches-zh-Hant.md) | [English](Branches.md) | [Japanese](Branches-ja.md) | [Korean](Branches-ko.md)

# 在 (110) 与 (211) 下嵌入矩阵

[秩的定义](Rank-zh-Hans.md) | [幂与对数](Epsilon-zh-Hans.md) | [Lean 计算实例](BranchExamples.lean)

## 已无条件证明逆映射与秩保持性的区间

[LowCut.lean](LowCut.lean) 的 `Low.segment.run?` 实现以下区间之间的双向转换。

| 一侧 | 范围 |
|---|---|
| 扩展 Buchholz | 从 0 到 psi_0(W_w + psi_1(W_1)) 的可数标准项，含端点 |
| 三行 BMS | 从空矩阵到 (000)(111)(110)(210) 的标准矩阵 |

w 是最小的无穷序数，W_a 为 psi_a(0)。矩阵采用从左向右的字典序。
求值使用 ytosk 的 `Val`，秩使用 googology-lean 的 `Rewrite.rank (bmsAllL_wf 2)`。

- 由 `Low.run_iff`，逆映射返回 M 等价于 M 属于该区间且求值为原项。
- `Low.rank_val` 和 `Low.run_iff_rank` 用秩表示同一对应。
- `Low.goals` 包含该区间的单射性、满射性、共尾性与秩保持性。单步展开保持性和可交换性仍有原来的反例。
- [LowSearch.lean](LowSearch.lean) 的 `Low.agrees` 表明，从 SRO 开始的 Lean 搜索在预算充分时也得到相同答案。`Low.checked` 检验了到达上端点的 10 次展开。

以上各项均不假设整个定义域上的下降性或共尾性。旧区间的上端点 psi_0(W_w + psi_1(w)) 位于该区间内部。

## 利用 (110) 的构造

将 M 的每列第一个分量加 d 的操作记为 shift(d,M)。设 P 为只有一个根的矩阵，其值为 psi_0(b)。

```text
put(P,M) = P ++ (110) ++ shift(2,M)
V(b,x)   = psi_0(b + psi_1(x))
U(P)     = P ++ (110)(210)
```

在 [Low.lean](Low.lean) 中证明了 (110) 的子列恰好是 M 的各个根，顺序也一致，且其值之和等于 M 的值 x。
P 中除根之外的列没有新的子列，下标也不会被后来追加的列改变。
因此，当和为标准形且 x 充分小时，put(P,M) 的值为 V(b,x)。

在 [LowStep.lean](LowStep.lean) 和 [LowTree.lean](LowTree.lean) 中分空矩阵、后继、极限三种情形，对所有展开结果使用归纳法。

- 若 M 为空，则在 P 后紧接 (110)。其秩为超过 P 的秩的最小 ε 数。
- 若 M 以 (000) 结尾，令 N 为删去末列所得的矩阵。展开时将 (110) 和 shift(2,N) 一起复制。
- 其他情况下，M 的展开与 put 可交换。M 的展开的共尾性传递给 V(b,x)。

在 [LowLimit.lean](LowLimit.lean) 和 [LowCut.lean](LowCut.lean) 中计算了 U(P) 的值和展开。
关于 P 的条件为 `Graft.Seed P b` 和 `Low.Large P (Om one)`。也用到了 U(P) 是标准矩阵这一点。

```text
evaluate(U(P)) = psi_0(b + psi_1(W_1))
U(P)[0]        = []
U(P)[n+1]      = put(P,U(P)[n])
evaluate(U(P)[n+1]) = fs(evaluate(U(P)),n)
```

这种情形下下标相差 1。根据 `Low.attach`，对小于 U(P) 的任意标准矩阵 M，put(P,M) 都是标准矩阵，且满足上述求值公式。
令 P = (000)(111)，计算实例如下。

| x | V(W_w,x) 的矩阵 |
|---|---|
| 0 | (000)(111)(110) |
| w | (000)(111)(110)(200)(300) |
| eps(0) | (000)(111)(110)(200)(310) |
| psi_0(W_w) | (000)(111)(110)(200)(311) |

## 利用 (211) 的构造

```text
A(k)    = SRO[k+1]
stem(k) = SRO[k] ++ (111)
piece(M) = (211) ++ shift(3,M)
pack(k,[M1,...,Mr]) = stem(k) ++ piece(M1) ++ ... ++ piece(Mr)
F(k,x) = psi_0(W_(...W_x...))    使用 W 共 k+1 次
```

[Construction.lean](Construction.lean) 的 `chain_iff` 给出了 pack 成为小于 A(k) 的标准矩阵的条件。
等价条件是每个 M 都标准，存在 n 使它们都不超过 A(k)[n]，且按从大到小的顺序排列。允许相同矩阵连续出现。其证明仅用了矩阵的展开关系。

在 [Groups.lean](Groups.lean) 和 [Terminal.lean](Terminal.lean) 的求值公式中，用到各 M 及其展开结果的求值均已证明且值 x 小于 A(k) 的值。

```text
t = 1 + w^x1 + ... + w^xr
evaluate(pack(k,[M1,...,Mr])) = F(k,w^t)
```

在 `Groups.all_correct` 中，利用关于严格小于目标的所有矩阵的归纳假设，推出非空列表的这一求值结果与秩相等。
这一归纳法尚未在全域完成。

[Spiral.lean](Spiral.lean) 处理在末尾再追加一个空矩阵的情形。m > 0 时展开结果的值为 F(k,w^t * m)，等于基本序列的第 m 项。
[Stem.lean](Stem.lean) 处理空列表。当 k > 0 时，stem(k) 展开成正数 m 个副本的值为 F(k,m)。

## 全域证明中的剩余情形

根据 [Gates.lean](Gates.lean) 中截至 `complete_of_late` 的整理，前缀 P 为 SRO[k] 或 pack(k,L)。
在 [Sibling.lean](Sibling.lean) 中证明了所需短扩展的标准性，在 [LowRange.lean](LowRange.lean) 中处理了大于 P 且不超过 U(P) 的区间。
剩余情形中出现的列如下。Q 表示后续列。

- P ++ (110)(210) ++ Q 且 Q 非空
- P ++ (110)(220) ++ Q 或 P ++ (110)(221) ++ Q
- P 为 pack 且紧随 P 的列为 (111)、(200)、(210) 之一

此列表给出必要条件，并未断言任意拼接这些列即可得到标准形。
