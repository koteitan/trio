[← Back](../README.md) | [Chinese (Simplified)](Lift-zh-Hans.md) | [Chinese (Traditional)](Lift-zh-Hant.md) | [English](Lift.md) | [Japanese](Lift-ja.md) | [Korean](Lift-ko.md)

# 直至 psi_0(W_w + psi_0(W_w)) 的逆映射

[转换与证明](Lift.lean) | [各区间共有的性质](Interface.lean) | [上一区间](Stack-zh-Hans.md)

令 `H = psi_0(W_w)`。`Ytosk.Inverse.Lift.segment.convert` 是
不超过 `psi_0(W_w + H)` 的可数标准项与字典序不超过 `(000)(111)(100)(211)` 的标准矩阵之间的双射。
包括上端点和空矩阵。直接使用 [Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean)。

## 转换规则

在 `x <= H` 中，设项 x 对应的矩阵为 M。
`psi_0(W_w + x)` 对应的矩阵是将 M 第一行的每个分量加 1，再在开头加两列 `(000)(111)` 得到的（`run_wrap`）。

| x | M | psi_0(W_w + x) 对应的矩阵 |
|---|---|---|
| 0 | 空 | (000)(111) |
| w | (000)(100) | (000)(111)(100)(200) |
| psi_0(W_1) | (000)(110) | (000)(111)(100)(210) |
| H | (000)(111) | (000)(111)(100)(211) |

```lean
import Inverse.Lift
open Ytosk.Inverse.Lift Googology.Notation.ExBuchholz

#eval segment.run? (.psi .nil (.cons Term.tw .nil (.psi .nil Term.tW)))
-- some [(0, 0, 0), (1, 1, 1), (1, 0, 0), (2, 1, 0)]
```

`run?` 处理区间内所有标准项，包括和。若在区间外或不是标准形，则返回 `none`。
在 `extends_stack` 中证明了与上一区间的转换结果一致。

## BMS 的秩

[googology-lean 的秩](https://github.com/koteitan/googology-lean/blob/main/Googology/Rank.lean)是由一步展开可达的各结果的秩决定的序数。
在[三行 BMS](https://github.com/koteitan/googology-lean/blob/main/Googology/Trans/BMS/common/AllL.lean) 中，空矩阵是停止状态。

```text
rank([]) = 0
rank(M)  = sup { rank(M[n]) + 1 | n = 0, 1, 2, ... }   (M 非空时)
```

这里 `M[n]` 是 `bmsAllL 2` 中下标为 n 的展开。ytosk 的 BM4 中复制次数为 n+1。
BM4 也允许复制次数为 0。两者的秩一致已在 [bm4_rank](../Inverse.lean) 中证明。

- `Cut.rank_injective` 表明，对所有小于 SRO 的标准矩阵，秩相同则矩阵相同。
- `Lift.run_iff_rank` 表明，当可数标准项 a 与小于 SRO 的标准矩阵 M 中至少一个在本区间内时，以下等价式成立。

```text
segment.run? a = some M  <=>  rank(M) = Term.val(a)
```

两者都在区间外时左边恒假，故不主张此等价式。

## 共尾性与剩余问题

`goals` 无额外假设地证明了单射性、满射性、共尾性和秩保持性。
单步展开的保持性及与展开的可交换性有[与先前相同的反例](../README-zh-Hans.md)。
以所有三行矩阵为陪域的 `goalsAll` 还有满射性的反例。

`rank_inverse_iff_above` 给出保持秩的逆映射在小于 SRO 的全域上成为双射的充要条件。
对象是小于 SRO、在字典序上大于本次上端点且末列不是零列的标准矩阵 M。
尚未证明其求值结果 v(M) 是标准项，且对任意自然数 k 都存在满足以下条件的复制次数 n。

```text
n >= k + 2
v(M)[k] <= v(expand M n) < v(M)
```
