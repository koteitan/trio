[← Back](../README.md) | [Chinese (Simplified)](Rank-zh-Hans.md) | [Chinese (Traditional)](Rank-zh-Hant.md) | [English](Rank.md) | [Japanese](Rank-ja.md) | [Korean](Rank-ko.md)

# 通过三行 BMS 的秩研究逆映射

[推导序型上界](Width-zh-Hans.md) | [秩保持性的基本证明](../../../rank.md) | [转换程序](../../README-zh-Hans.md) | [Lean 运行示例](RankExamples.lean)

## 已知结果及其范围

设 `w` 为最小的无穷序数，`W_a = psi_a(0)`。

| 对象 | 已用 Lean 证明的内容 |
|---|---|
| 小于 SRO 的所有标准矩阵 | 秩的唯一性、秩的范围、分解为按根求和 |
| 不超过 `psi_0(W_w + psi_1(w))` 的所有可数标准项 | ytosk 求值的逆映射、共尾性、秩保持性以及从 SRO 开始的 Lean 搜索的终止性 |
| 所有可数标准项 | 在 [Criterion.lean](Criterion.lean) 的 `probe_iff` 中证明了某条件与全域命题等价。该条件本身的全域证明尚未完成 |

## 从较小的矩阵计算秩

[Rank.lean](Rank.lean) 的 `BMRank.rank` 为 BM4 展开关系的秩。
也允许复制次数为 0。与原 googology-lean 的三行 BMS 的秩的一致性
由 [Inverse.lean](../Inverse.lean) 的 `bm4_rank` 保证。

```text
B([]) = 0
B(M)  = sup_n (B(M[n]) + 1)    (M 非空时)
```

根是第一个分量为 0 的列。设 A 为单根矩阵，用所有同样只有一个根且
字典序小于 A 的标准矩阵 D 定义下标 I。

```text
I(A) = sup { I(D) + 1 | D < A }
B(A) = w ^ I(A)
```

这就是 `index_eq` 和 `principal_bms`。例如，`(000)` 的下标为 0，秩为 1。
在 A 后追加 `(100)`，下标增加 1，秩变为右乘 w 的结果。
这是因为展开结果是排列 n 个 A 所得的矩阵。

若有多个根，将按根分隔的部分从左向右依次记为 A1, ..., Ar，则

```text
B(M) = w ^ I(A1) + ... + w ^ I(Ar)
I(A1) >= ... >= I(Ar)
```

成立。`cnf` 给出这一分解，反之，`assemble` 表明按这一顺序排列即可得到标准形。
这里的和为序数和，故保留顺序。到此为止没有使用关于 ytosk 求值的猜想。

## 仅凭秩即可确定对应对象的范围

在 [Common.lean](Common.lean) 中，`H = height` 是 SRO 矩阵本身的 BMS 秩，
`L = ceiling` 是 googology-lean 的 `Ord.psi Lam 0`。

- 标准矩阵的秩恰好遍历从 0 到 H（不含）的每个序数一次（`matrices`）。
- 可数标准项的值恰好遍历从 0 到 L（不含）的每个序数一次（`terms`）。

因此若 `Term.val(a) < H`，则存在唯一与 a 同秩的矩阵。
`Common.atRank` 是选出这一矩阵的非计算性映射。
`Common.convert` 在定义域外返回空矩阵。秩保持定理要求满足上述范围条件。
`Common.goals` 的满射性反例针对陪域取为包含非标准形在内的全体三行矩阵的情形。

将对所有同秩的配对按 ytosk 的方法对矩阵求值都得到原项这一条件
记为 `Agreement`。若满足该条件则推出 `L <= H`（`lower`）。
事实上，SRO 的直接展开给出一列值已知且在 L 中共尾的项。
若 H 小于 L，则可选取这样的一个项，其值不小于 H。
对应展开矩阵的秩小于 H，因此另一个具有该秩的项也成为同一矩阵的值。这与求值结果的唯一性矛盾。

全域命题 `Forest.Complete` 等价于 `Agreement` 和 `H <= L` 同时成立。
仅凭 H 与 L 相等，不能确定与指定的 ytosk 求值的一致性。

## 已证区间与搜索

[Powers.lean](Powers.lean) 使用在 `(110)` 后接 k 个 `(200)` 的序列。
若前缀为 `(000)(111)`，则对所有自然数 k 已证明如下对应。

```text
psi_0(W_w + psi_1(k))  <->  (000)(111)(110)(200)^k
psi_0(W_w + psi_1(w))  <->  (000)(111)(110)(200)(300)
```

右边的幂表示序列重复。将第二行的矩阵以复制次数 k 展开就得到第一行的矩阵。
`Powers.segment.run?` 可在不超过上端点的范围执行。对于区间内的输入，同秩的标准矩阵
与运行结果一致（`run_iff_rank`）。单步保持性及通过更换展开编号实现可交换性都存在
从 `(000)(111)` 到 `(000)(100)` 的反例。

[Search.lean](Search.lean) 的 `checked` 在从 SRO 到该上端点的 14 步中，
检验每步复制次数更少的候选矩阵是否全部落在已证区间内。
根据 `agrees`，对不超过上端点的每个输入，只要 Lean 的 `search` 的预算充分大，结果就稳定。
Python 版逐列检查，因此与这里形式化的 Lean 搜索步骤不同。

## 将剩余条件分解为有限计算

[Criterion.lean](Criterion.lean) 的 `probe_iff` 表明以下命题等价于全域命题。

对超过上端点的可数标准项 a，假设在某一预算下 `search` 返回 M。
对任意自然数 j, n，都存在满足以下三个条件的 i 和预算 l。

1. `i < l`，且对项的基本序列有 `a[j] <= a[i]`。
2. `search a[i] l` 返回矩阵 C。
3. 按字典序有 `M[n] <= C`。

固定 l 后可用 `probe a M j n l` 判定。l 的存在性是关于无穷多个输入的命题。

此条件充分有两个原因。

- 对任意项，其上都有搜索成功的项（`Search.marker`）。从那里不断选取不低于目标的更小成功项，由良基性必到达目标（`total`）。
- 矩阵的每个展开结果都不超过某个较小成功项的矩阵，故矩阵的秩不超过项的值（`upper`）。反之，若首次出现秩过小的输出，该秩的矩阵已被较小的项占用。这与求值唯一性矛盾（`lower`）。

另一充分条件汇总于 [Limit.lean](Limit.lean) 的 `complete_of_indices`。
此时只需处理只有一个根、超过 `Series.summit`、中间也没有 `(100)` 且末列也不是 `(110)` 的情形。
这一归纳法还同时证明根的参数的标准性。

## SRO 正下方的共尾性

在 [Markers.lean](Markers.lean) 中，对直接展开 SRO 得到的每个矩阵，已对所有复制次数证明求值公式。
令 `A[k] = SRO[k+1]`，`W^r(x)` 表示将 `x -> W_x` 重复 r 次的操作。
这里 `A[k]` 的方括号表示矩阵编号，`A[k][n]` 的第二对方括号表示展开。

```text
F(k,x) = psi_0(W^(k+1)(x))
t(k,0) = w^2
t(k,n+1) = F(k,t(k,n))

evaluate(A[k])    = psi_0(W^(k+2)(1))
evaluate(A[k][0]) = 0
evaluate(A[k][n]) = t(k,n)                  (n >= 1)
```

`t(k,0)` 是递推式的初值。复制次数为 0 的矩阵为空。
`Markers.direct_step` 表明任何展开结果的值都严格减小。
`cofinal_step` 表明，对小于原值的任意标准项，用任意大的复制次数都可找到超过该项的展开结果。
根据 `all_hits`，复制次数为正时，Lean 搜索可从该项恢复原展开结果。
因而 `Criterion.Test` 对每个 `A[k]` 成立（`all_pass`）。
仅凭此结果无法推出小于 `A[k]` 的所有矩阵的秩保持性。

## 分别考察两个方向

在 [Directions.lean](Directions.lean) 中，`Hit(a,A)` 表示存在某个有限预算使 Lean 的 `search`
从 a 返回 A。下列两项可选取不同的项作为见证。

- **输出侧**。若 `Hit(a,A)` 成功且 A 非空，则对任意展开结果 `A[n]`，
  存在满足 `c < a` 且 `A[n] <= C` 的 `Hit(c,C)`。这等价于 `Desc3`（`outputs_iff`）。
- **输入侧**。若 `Hit(a,A)` 成功，则对任意 `b < a`，
  存在满足 `b <= c < a` 的 `Hit(c,C)`。这等价于所有输入均有有限预算（`inputs_iff`）。
  在 `Desc3` 下还等价于 `EvalCof`（`cof_iff`）。

仅假设输出侧，则所有标准矩阵都是某个成功项的输出，且可推出 `B(A) <= Term.val(a)`。
若能证明两个条件，则可推出全域的秩保持性（`independent`）。
两者均已在不超过 `psi_0(W_w + psi_1(w))` 的范围以及 SRO 正下方的 `A[k]` 处证明。
对其余成功实例还需要统一证明（`output_iff` 和 `input_iff`）。
