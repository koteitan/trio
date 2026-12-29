[← Back](../README.md) | [Chinese (Simplified)](Stack-zh-Hans.md) | [Chinese (Traditional)](Stack-zh-Hant.md) | [English](Stack.md) | [Japanese](Stack-ja.md) | [Korean](Stack-ko.md)

# 直至 psi_0(W_w + w) 的逆映射

[证明与运行示例](Stack.lean) | [区间逆映射](Cut.lean) | [矩阵拼接](Blocks.lean) | [先前区间](README-zh-Hans.md)

`Ytosk.Inverse.Stack.segment.convert` 将不超过 `psi_0(W_w + w)` 的可数标准项
转换为字典序不超过 `(000)(111)(100)(200)` 的标准矩阵。包括两端。
`(100)` 是单列 `(1,0,0)` 的简写。求值使用 [Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean)。
在此区间内既不假设 `Desc3`，也不假设 `EvalCof`。

## 使用方法

```lean
import Inverse.Stack
open Ytosk.Inverse.Stack Googology.Notation.ExBuchholz

#eval segment.run? (.psi .nil (.cons Term.tw .nil Term.tw))
-- some [(0, 0, 0), (1, 1, 1), (1, 0, 0), (2, 0, 0)]
```

`run_iff` 给出输出为 `some M` 的充要条件。
矩阵是小于 SRO 且不超过上端点的标准矩阵，输入项等于该矩阵的值。
对区间外或非标准的项返回 `none`。无需搜索上限。
根据 `extends_interval` 和 `extends_blocks`，先前区间内得到的结果保持不变。

## googology-lean 转换映射的性质

| 性质 | 到对应的标准矩阵区间 (`goals`) | 到全体三行矩阵 (`goalsAll`) |
|---|---|---|
| 单步展开的保持性 | 有反例 | 有反例 |
| 与展开的可交换性 | 有反例 | 有反例 |
| 单射性 | 已证明 | 已证明 |
| 满射性 | 已证明 | 有反例。SRO 没有原像 |
| 共尾性 | 已证明 | 已证明 |
| 秩保持性 | 已证明 | 已证明 |

共尾性指的是，对转换后的矩阵展开一次得到的结果，也可以先将原项展开一次再转换，
从那里对矩阵再展开有限次到达。允许零次。
`psi_0(W_w)[0] = w` 是单步展开保持性的反例。对应矩阵之间至少需要两步。

## 直至上端点的证明

令 `L(k)` 为在 `(000)(111)` 后依次排列 k 列 `(100)` 所得的矩阵。
`v` 表示 Ytosk 的求值，`M[n]` 表示以复制次数 n 展开。

```text
S = (000)(111)(100)(200)
v(S) = psi_0(W_w + w)
S[n] = L(n)
v(L(k)) = psi_0(W_w + k)
v(L(k+1)[n]) = v(L(k)) * n
```

最后一式展开后排列 n 个 `L(k)`。若 n 为 0，则为空矩阵。
`Tree.join` 以零列为界拼接矩阵，并证明后续展开中的值下降及共尾性。
在关于 k 的归纳法中应用这一点得到 `line_tree`。
`Cut.convert` 在每一步选择最先达到或超过目标值的展开。由于值严格下降，故终止。

## 小于 SRO 的全域上的剩余条件

根据 `rank_inverse_iff_above`，在全域上保持秩的逆映射成为双射的充要条件为
`Above`。对象为小于 SRO 的标准矩阵中，字典序大于 S 且末列不是零列的矩阵 M。
尚未证明其值为标准项，且对任意自然数 k 都存在满足下式的 n。

```text
n >= k + 2
v(M)[k] <= v(M[n]) < v(M)
```

这里 `v(M)[k]` 为项的基本序列的第 k 项。
