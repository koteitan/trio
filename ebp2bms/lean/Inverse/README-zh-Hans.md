[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# Ytosk 逆映射已证明共尾性的范围

[全域问题](../README-zh-Hans.md) | [区间证明](Cofinal.lean) | [运行示例](Examples.lean) | [上端点的倍数](Multiples.lean) | [剩余条件](Remaining.lean)

记 `H = psi_0(W_w)`。`W_w` 表示下标为 `w` 的大写欧米伽。
对满足 `0 <= a <= H` 的所有可数标准项，无需指定搜索上限即可计算 `Interval.convert`。
不假设 `Desc3` 和 `EvalCof`。直接使用求值关系 [Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean)。

`Interval.image` 的像是第三行全为零的标准矩阵与上端点 `(0,0,0)(1,1,1)` 组成的集合。
包含空矩阵。对标准矩阵，只需检查第二列的第三个分量是否为零，即可判定是否属于两行范围。
列数不足时按零处理（`std2_test`）。

| 性质 | 从该区间到上述像的映射 |
|---|---|
| 定义 | 可计算。与求值关系的等价性见 `spec` |
| 单步展开的保持性 | 有反例 |
| 与展开的可交换性 | 有反例 |
| 单射性 | `injective` |
| 满射性 | `onto` |
| 共尾性 | `cofinal`、`full_cofinal` |
| 秩保持性 | `rank`、`full_rank`、`rank_val` |

`Interval.goals` 和 `Interval.goalsAll` 是 googology-lean 的 `TransGoals`。
后者的陪域为 `bmsAllL 2` 中所有矩阵，故满射性有反例。

## 计算

```lean
import Inverse.Cofinal
open Ytosk.Inverse.Interval Googology.Notation.ExBuchholz

#eval run? Term.tw
-- some [(0, 0, 0), (1, 0, 0)]
#eval run? (.cons .nil Term.tW Term.tw)
-- some [(0, 0, 0), (1, 1, 0), (0, 0, 0), (1, 0, 0)]
```

`run?` 判定项是否标准以及是否在范围内，若超出范围或不是标准项，则返回 `none`。
`run_iff` 给出输出的充要条件。
旧版 Lean 的 `search` 在此区间内也能在充分大的有限预算下返回相同答案（`search_iff`）。
Python 版使用前缀的搜索的终止性仍是另一个问题。

## 共尾性的两个方向

- `eval_cof` 表明，对小于矩阵的值的任意标准项 `t`，都存在一次展开使值不小于 `t`。从而可以在逆映射的每一步选取复制次数。
- `cofinal` 表明，对转换后的矩阵展开一次所得到的结果，也可以先将原项展开一次再转换，然后对矩阵展开有限次到达。允许零次。

证明利用了以下性质，即不同复制次数所得到的长度若不同，则展开结果的值也不同。
因此，用自然数为这些值编号时，编号没有上界（`large_index`）。
另一方面，`H[0] = w` 在矩阵侧至少需要两步。
若 `k >= 1`，则 `H[k]` 对应于上端点以复制次数 `k+1` 展开所得的矩阵（`high_match`）。

## 三行全域的剩余问题

`P = (0,0,0)(1,1,1)(1,0,0)` 的值为 `psi_0(W_w + 1)`。
复制次数为 `n` 时展开的值为 `H * n`，与 Ytosk 的基本序列的第 `n` 项相同（`Multiples.exact_fs`）。

根据 `Remaining.full_inverse_iff`，若要证明在小于 SRO 的全域上保持秩的逆映射的双射性，
以下条件 `Bounds` 是充要条件。**此条件的一般证明尚未完成**。

对象为小于 SRO、长度至少为 3、第二列为 `(1,1,1)` 且末列非零的标准矩阵，但不包括 `P`。
只需每个矩阵 `M` 的值 `v(M)` 都是标准项，且对所有自然数 `k` 都存在满足下式的复制次数 `n`。
这里 `v(M)[k]` 表示 Ytosk 的基本序列。

```text
n >= k + 2
v(M)[k] <= v(expand M n) < v(M)
```

增加复制次数时，原展开成为新展开的前缀。
由这一关系和 BM4 的良基归纳法可推出所有复制次数下的下降性。
