[← Back](../README.md) | [Chinese (Simplified)](Grove-zh-Hans.md) | [Chinese (Traditional)](Grove-zh-Hant.md) | [English](Grove.md) | [Japanese](Grove-ja.md) | [Korean](Grove-ko.md)

# 直至 000 111 210 200 111 210 的逆映射与秩保持性

[全域中剩余的输入项](Width-zh-Hans.md) | [在 A(w+1) 以下再走一步](OmegaBundle-zh-Hans.md) | [上一区间](Weak-zh-Hans.md) | [区间定理](GroveCap.lean) | [拆分项再转换的函数](GroveConvert.lean) | [全域的课题](Forest.lean)

三位数字表示矩阵的一列。令 w 为 omega，W_i 为 psi_i(0)，U(x) 为 psi_w(x)。

    F = 000 111 210 200
    t = U(W_w + 1)
    D = F 111 210
    c = psi_0(t + U(W_1))

根据 [Diagonal.run_iff](GroveCap.lean)，区间逆映射按照 ytosk 的 Val 将不超过 D 的标准矩阵与从 0 到 c 的标准项对应起来。包括两端。
同一文件中的 rank_val 证明了输出矩阵在 bmsAllL 2 中的秩与输入项的 Term.val 一致。
locate_iff_rank 表明，若输入项不超过 c 或候选矩阵不超过 D，则前缀搜索返回该矩阵等价于秩相等。

## 拆分输入后转换

当输入具有以下形式时，可分别转换各 x_i。

    psi_0(t + U(x_1) + ... + U(x_k))

设各 x_i 均小于 W_1。根据 [valid_iff](GroveConvert.lean)，上述项为标准形的充要条件为以下两条。

1. 所有 x_i 都为标准项，且 x_i < c。
2. x_1 >= ... >= x_k。允许相同的值连续出现。

[convert?](GroveConvert.lean) 检查这些条件。若满足，从 F 开始，对于每个 x_i 放置一列 111，再将 x_i 的原像的所有列的第一个分量加 2 后接在后面。

```lean
import Inverse.GroveConvert
open Ytosk Ytosk.T Ytosk.Inverse.Grove.Diagonal

#eval convert? [one,z]
-- some [(0,0,0),(1,1,1),(2,1,0),(2,0,0),(1,1,1),(2,0,0),(1,1,1)]
#eval convert? [z,one]
-- none
```

convert_spec 给出与区间逆映射的一致性，convert_rank 给出秩保持性，Valid.search 给出与前缀搜索的一致性。
在[构造的证明](GroveAssembly.lean)中，利用较小矩阵可复制任意多次，证明整个输出是标准矩阵。

## 上端点处的展开

M[n] 表示 BM4 中复制次数为 n 的展开。

| M | 值 |
|---|---|
| F | psi_0(t) |
| F 110 221 320 300 220 | psi_0(t + W_2) |
| F 111 | psi_0(t + W_w) |
| F 后接 n 个 111 | psi_0(t + W_w * n) |
| F 111 200 | psi_0(t + U(1)) |
| D | c |

- [GroveTower](GroveTower.lean) 处理 220 的展开中只有深度增加的四列副本。令 b(0) = 0、b(n+1) = psi_1(t + b(n))，则第 n 次展开的值为 psi_0(t + b(n))。[GroveCut](GroveCut.lean) 的 line_run 通过前缀搜索得到该矩阵。
- [GroveHigh](GroveHigh.lean) 中 111 的展开使深度和下标都增加。第 n+2 次展开的值为 psi_0(t + psi_(n+1)(t))。第 0 次展开为空矩阵，第 1 次展开为 F。
- 根据 [GroveMarkers](GroveMarkers.lean) 的 expansion 和 fs_eq，F 111 200 的第 n 次展开为 F 后接 n 个 111，值等于基本序列的第 n 项。
- [GroveCap](GroveCap.lean) 的 iter_tree 表明 D[n+1] 的值为 a(n)。这里 a(0) = psi_0(t + W_w)，a(n+1) = psi_0(t + U(a(n)))。iter_run 表明 a(n) 的原像是 D[n+1]。

## 全域的剩余条件

[GroveStandard](GroveStandard.lean) 的 Peak.rule 不把开头固定为 F，而是处理在满足条件的开头部分之后追加 110 221 320 300 220 的情形。
根据 [Diagonal.complete_above](GroveCap.lean)，全域目标 Forest.Complete 等价于以下命题。

    对所有标准矩阵 B，若已对小于 B 的矩阵给出证明，
    且 Weak.Blocks.Pending Peak.rule B 并且 rank D < rank B，
    则 evaluate B 是标准项，且 rank B = BMRank.value (evaluate B) 成立。

这一最后的一般命题尚未证明。
