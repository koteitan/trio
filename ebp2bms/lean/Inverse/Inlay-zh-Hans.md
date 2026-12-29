[← Back](../README.md) | [Chinese (Simplified)](Inlay-zh-Hans.md) | [Chinese (Traditional)](Inlay-zh-Hant.md) | [English](Inlay.md) | [Japanese](Inlay-ja.md) | [Korean](Inlay-ko.md)

# 直至 000 111 210 210 110 221 320 300 411 510 510 210 310 400 的秩保持性

[上一区间](Arbor-zh-Hans.md) | [整个区间的定理](InlayCut.lean) | [剩余区间的划分](OmegaPartition-zh-Hans.md)

每列用三位数字表示，空格表示列的拼接。下表每行中，不超过左侧矩阵的所有标准矩阵与不超过右侧项的所有可数标准项相对应。

    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    P = 000 111 210 210
    Q = P 110 221 320 300 411 510 510

| 矩阵上端点 | 项上端点 |
|---|---|
| P | C |
| P 110 221 320（上次） | psi_0(A + psi_1(U(W_2))) |
| Q | psi_0(A + psi_1(B)) |
| Q 210 | psi_0(A + psi_1(B + W_1)) |
| Q 210 310 | psi_0(A + psi_1(B + psi_1(W_1))) |
| Q 210 310 400（本次） | psi_0(A + psi_1(B + psi_1(psi_1(1)))) |

## 上端点处的展开

记最后一行的矩阵为 R，对应项为 t。[expand_roof 和 eval_expand](InlayCut.lean) 对所有自然数 n 证明了下列两式。

    R[n] = Q 210 (n 个 310)
    evaluate(R[n]) = t[n] = psi_0(A + psi_1(B + psi_1(W_1 * n)))

例如 R[0] 为 Q 210，R[1] 为 Q 210 310，R[2] 为 Q 210 310 310。
这种逐下标的一致性是在上端点 R 处证明的。在整个区间上则使用以下共尾性。

## 转换的性质

导入 `Inverse.InlayCut`，使用 `Ytosk.Inverse.Inlay.Bound` 中的定理。
无需假设全域的下降性或共尾性。

| 定理 | 内容 |
|---|---|
| `rank_all`、`rank_val` | 每个矩阵的秩与其求值结果表示的序数相同。将逆转换的输出嵌入 googology-lean 的 `bmsAllL 2` 后仍保持输入的秩 |
| `run_iff`、`extends_segment` | 用 ytosk 的 `Val` 刻画区间内的逆转换。在原区间上输出不变 |
| `search_iff`、`agrees` | 从 SRO 出发的搜索在次数充分多时成功，之后仍返回同一矩阵 |
| `locate_iff_rank` | 若输入项和候选矩阵至少一者位于区间内，前缀搜索返回该候选等价于秩相等 |
| `onto`、`cofinal` | 每个矩阵都有原像。对输出矩阵的任一单步展开结果，都可选取输入项的一次展开结果，从其转换所得的矩阵经零次或多次展开到达前者 |

## 证明结构

1. [InlayStep](InlayStep.lean) 处理将 P 提升三层所得的 300 411 510 510。当参数小于 C 时可用上一区间的证明。C 本身通过其基本序列处理。
2. [InlayClose](InlayClose.lean) 的 `Front.close` 将已证明的矩阵提升两层后追加在末尾。[InlayLimit](InlayLimit.lean) 的 `diagonal` 从反复追加所得的基本序列推出上端点的对应。
3. [InlayBranch](InlayBranch.lean) 的 `add_all` 在 210 之下将任意已证明的矩阵提升三层，追加在已可读取的部分之后。若为后继数，复制包含紧前矩阵的块。若为极限数，用参数的基本序列项从上方覆盖矩阵的展开结果。
4. [InlayRun](InlayRun.lean) 的 `extend` 表明，追加一个 310 后仍可用相同的构造。[InlayEnd](InlayEnd.lean) 的 `all_rows` 和 `end_closed` 处理任意多个 310 及其极限。

## 剩余范围

根据 [inlay_partition](InlayCut.lean)，[第一个区间 First](OmegaPartition-zh-Hans.md) 中剩下的是大于 R 直至 000 111 210 310 的部分。后者的值为 psi_0(U(U(W_1)))。更高区间及小于 SRO 的全域的秩保持性也尚未证明。
