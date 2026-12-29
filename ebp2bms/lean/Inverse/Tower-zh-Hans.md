[← Back](../README.md) | [Chinese (Simplified)](Tower-zh-Hans.md) | [Chinese (Traditional)](Tower-zh-Hant.md) | [English](Tower.md) | [Japanese](Tower-ja.md) | [Korean](Tower-ko.md)

# 直至 psi_0(W_w + W_1) 的逆映射

[Lean 证明](Tower.lean) | [秩相等的理由](../../../rank.md) | [上一区间](Lift-zh-Hans.md)

记上端点为 `L = psi_0(W_w + W_1)`，对应矩阵为 `P = (000)(111)(110)`。
`Tower.segment.convert` 是不超过 L 的可数标准项与字典序不超过 P 的标准三行矩阵之间的双射。
此区间的共尾性和秩保持性已在无额外假设的条件下证明。求值关系使用 [Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean)。

## 转换规则

令 `F(x) = psi_0(W_w + x)`。
当 `x < L` 时，可从 x 的转换结果直接构造 F(x) 的矩阵。

1. 将每列 `(a,b,c)` 改为 `(a+1,b,c)`。
2. 在最左侧加上 `(000)(111)`。

例如，`F(0)` 变为 `(000)(111)`，`F(F(0))` 变为 `(000)(111)(100)(211)`。
当参数为 `W_1` 时，特别返回 P。当参数为 L 本身时，`F(L)` 不是标准项，结果为 `none`。

```lean
import Inverse.Tower
open Ytosk.Inverse.Tower Googology.Notation.ExBuchholz

#eval run? (wrapTerm (wrapTerm .nil))
-- some [(0, 0, 0), (1, 1, 1), (1, 0, 0), (2, 1, 1)]
#eval run? (wrapTerm Term.tW)
-- some [(0, 0, 0), (1, 1, 1), (1, 1, 0)]
```

`run?` 递归应用这一规则，对剩余项使用区间的一般搜索。
在 `run_spec` 中对所有输入证明了与一般搜索的一致性。也处理和，对非标准项或区间外的项返回 `none`。
根据 `extends_lift`，在上一区间转换成功的结果也保持不变。

## 同一上端点处的基本序列有何区别

`F^k(x)` 表示将 F 作用于 x 共 k 次所得的项。下标 n 从 0 开始。

| 系统 | 从上端点开始的第 n 次展开 |
|---|---|
| ytosk 的 ψ 基本序列 | `F^(n+1)(0)` |
| googology-lean 的 ψ 基本序列 | `F^(n+1)(1)` |
| googology-lean 的 BMS | 在 BM4 中以复制次数 n+1 展开 P 所得的矩阵 |

`peak_fs` 与 `exb_step` 给出两个基本序列。根据 `interleave`，对每个 n 有

```text
F^(n+1)(0) < F^(n+1)(1) < F^(n+2)(0)
```

将 googology-lean 的 ψ 项和 BMS 按同一下标展开一次比较，结果如下。

| n | 用 BMS 展开 P | 用 ψ 基本序列展开 L 后再转换 |
|---|---|---|
| 0 | (000)(111) | (000)(111)(100) |
| 1 | (000)(111)(100)(211) | (000)(111)(100)(211)(200) |
| 2 | (000)(111)(100)(211)(200)(311) | (000)(111)(100)(211)(200)(311)(300) |

**右侧矩阵的末尾恰好多一列 `(n+1,0,0)`**（`converted_step`）。
左侧矩阵的列数总为偶数，右侧则为奇数，因此重新选取下标也不会一致（`no_matching_index`）。
再将右侧矩阵按下标 0 展开一次，最后一列消失，即得到左侧矩阵（`delete_last`）。
这是不满足单步展开保持性却满足共尾性的具体例子。

## 证明要点与剩余范围

`upgrade` 与 `inner` 表明，即使按上述规则嵌入三行参数，其内部引用的列及对应的值也保持对应。
`pack_tree` 将此对应推广到全部展开结果。末列为零列时，使用整个矩阵的有限次重复，
其他情形则使用参数的展开。`child` 处理 P 的各展开结果，`segment` 将范围扩至含上端点。

在 `goals` 和 `goalsAll` 中，单步展开保持性与可交换性有反例。以全部三行矩阵为陪域的 `goalsAll` 还有满射性的反例。

小于 SRO 的全域上保持秩的逆映射成为双射所余的充要条件见 `rank_inverse_iff_above`。
对字典序大于 P 且末列非零的小于 SRO 的标准矩阵 M，尚未证明其值 v(M) 是标准项，
且对任意自然数 k 存在满足下式的复制次数 n。

```text
n >= k + 2
v(M)[k] <= v(expand M n) < v(M)
```

这里 `v(M)[k]` 表示 ytosk 基本序列的第 k 项。
