[← Back](../README.md) | [Chinese (Simplified)](Spire-zh-Hans.md) | [Chinese (Traditional)](Spire-zh-Hant.md) | [English](Spire.md) | [Japanese](Spire-ja.md) | [Korean](Spire-ko.md)

# 直至 000 111 210 210 110 221 320 300 411 510 510 210 320 430 的秩保持性

[上一区间](Inlay-zh-Hans.md) | [秩与逆转换](SpireCut.lean) | [剩余区间的划分](OmegaPartition-zh-Hans.md)

与上次相同，三位数字表示一列。使用以下简写。

    Q = 000 111 210 210 110 221 320 300 411 510 510
    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    V(x) = psi_0(A + psi_1(B + x))

| 矩阵上端点 | 对应项 | 证明 |
|---|---|---|
| Q 210 310 400 | V(psi_1(psi_1(1))) | [上次](InlayCut.lean) |
| Q 210 320 | V(psi_1(W_2)) | [SpirePair](SpirePair.lean) |
| Q 210 320 430 | V(psi_1(W_3)) | [SpireTriple](SpireTriple.lean) |

已证明不超过最后一行上端点（含）的所有标准矩阵的秩保持性。
对不超过对应项的所有可数标准项，也得到从 SRO 开始的搜索与前缀搜索的正确性、满射性和共尾性。
在 Lean 中导入 `Inverse.SpireCut`，使用 `Ytosk.Inverse.Spire.Bound`。
主要定理为 `rank_all`、`rank_val`、`search_iff`、`locate_iff_rank`、`onto`、`cofinal`。

## 两个上端点处的展开

| n | (Q 210 320)[n] | (Q 210 320 430)[n] |
|---|---|---|
| 0 | Q | Q 210 |
| 1 | Q 210 | Q 210 320 |
| 2 | Q 210 310 | Q 210 320 420 |
| 3 | Q 210 310 410 | Q 210 320 420 520 |

左侧从 210 开始排列 n 个第二个分量为 1 的列。右侧在 210 后从 320 开始排列 n 个第二个分量为 2 的列。两者的第一个分量均依次增加 1。

左侧序列中，**n+1 个副本**对应于项的基本序列的第 n 项。右侧序列中，**n 个副本**对应第 n 个基本序列项。
[eval_child](SpirePair.lean) 和 [step_eval](SpireTriple.lean) 对所有自然数 n 证明了以下等式。

    evaluate((Q 210 320)[n+1])   = V(psi_1(W_2))[n]
    evaluate((Q 210 320 430)[n]) = V(psi_1(W_3))[n]

## 处理任意有限下标的一般定理

[forest_rank](SpireCut.lean) 可独立于具体上端点使用。对矩阵 M 和项 x 设以下三个条件。

1. `Levels.Word 3 M x` 成立。这表示从深度 3 开始的正有限下标的森林。在叶子处也可放置已证明转换正确的可数项的矩阵，按深度相应提升。
2. D = Q 210 M 是标准矩阵。
3. V(psi_1(x)) 是标准项。

此时 D 的求值结果为 V(psi_1(x))，其表示的序数等于 D 的秩。此外，对不超过 D 的所有标准矩阵也保持秩。下标的大小和嵌套深度均无统一上限。

证明的核心是 [finite_indices](SpireGeneral.lean)。使用项的序的良基性 `wf_OT`。在 [SpirePath](SpirePath.lean) 中跟踪末尾的项，在 [SpireFactor](SpireFactor.lean) 中确定复制起点和终点。若复制回到开头的 210，则同一深度有多项并列。[SpireStage](SpireStage.lean) 的 `copies` 处理此情形。

对本次上端点，直接读取各列会在内部出现 psi_1(psi_2(W_3))，不满足条件 3。[triple_pre](SpireTriple.lean) 使用 [Levels.normal](LevelNormal.lean) 将其标准化为 psi_1(W_3)。对展开结果可应用上述一般定理。

## 剩余范围

根据 [spire_partition](SpireCut.lean)，[First](OmegaPartition-zh-Hans.md) 中剩下的部分是大于 Q 210 320 430 直至 000 111 210 310 的范围。小于 SRO 的全域证明还需要更高的区间。
