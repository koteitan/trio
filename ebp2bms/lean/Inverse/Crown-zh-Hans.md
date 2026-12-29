[← Back](../README.md) | [Chinese (Simplified)](Crown-zh-Hans.md) | [Chinese (Traditional)](Crown-zh-Hant.md) | [English](Crown.md) | [Japanese](Crown-ja.md) | [Korean](Crown-ko.md)

# 直至 Q 210 321 310 420 530 的秩保持性

[上一区间](Spire-zh-Hans.md) | [秩与逆转换](CrownCut.lean) | [整体划分](OmegaPartition-zh-Hans.md)

三位数字表示一列。沿用上次的简写。

    Q = 000 111 210 210 110 221 320 300 411 510 510
    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    V(x) = psi_0(A + psi_1(B + x))

| 上端点 | 求值结果 |
|---|---|
| Q 210 320 430 （上次） | V(psi_1(W_3)) |
| Q 210 321 | V(psi_1(W_w)) |
| Q 210 321 310 420 530 | V(psi_1(W_w + psi_1(W_3))) |

已证明不超过最后一行的**全部标准矩阵**的秩保持性。在 Lean 中导入 `Inverse.CrownCut`，使用 `Ytosk.Inverse.Crown.Bound` 中的定理。

- `rank_all` 给出矩阵的秩与求值结果所表示的序数的一致性。
- `search_iff` 表明，对不超过上端点的值的可数标准项，从 SRO 出发的搜索与区间逆转换返回相同矩阵。
- `locate_iff_rank` 联系前缀搜索的成功与秩相等。`onto` 和 `cofinal` 给出该区间的满射性和共尾性。
- 由 `extends_segment`，上次逆转换返回的矩阵保持不变。

## Q 210 321 的基本序列

令 G = Q 210 321。根据 [expand_limit](CrownGeneral.lean)，G[n] 是在 Q 后按 j 从 0 到 n-1 依次追加 (2+j,1+j,0) 所得的矩阵。

| n | G[n] | evaluate(G[n]) | evaluate(G)[n] |
|---|---|---|---|
| 0 | Q | V(0) | V(psi_1(1)) |
| 1 | Q 210 | V(W_1) | V(psi_1(W_1)) |
| 2 | Q 210 320 | V(psi_1(W_2)) | V(psi_1(W_2)) |
| 3 | Q 210 320 430 | V(psi_1(W_3)) | V(psi_1(W_3)) |
| 4 | Q 210 320 430 540 | V(psi_1(W_4)) | V(psi_1(W_4)) |

[exact_indices](CrownLimit.lean) 表明，两边相等的充要条件为 n >= 2。秩的证明使用第 n+2 个展开结果。即使去掉最初两项，仍有展开结果可作为任意基本序列项的上界。

再令 H = G 310 420 530，则 H[n] 是在 G 310 后追加 n 个 (4+j,2,0) 所得的矩阵。此时根据 [Upper.step_eval](CrownUpper.lean)，从 n = 0 开始两边对所有 n 都相等。

## 可处理的标准化

上次把 Q 210 下出现的正有限下标的树直接读作项，并假设它是标准项。例如对 Q 210 320 430，需要单独证明将 psi_1(psi_2(W_3)) 改为 psi_1(W_3)。

本次的 [forest_rank](CrownCut.lean) 可在 Q 210 M 是标准矩阵、`Normal.Body (Levels.idx 0) 3 M x` 成立且 V(psi_1(x)) 是标准项时使用。Body 记录树内部的标准化过程。[normalized](CrownGeneral.lean) 对标准化后的参数 x 使用良基归纳法处理这一过程。每一步将末尾分成六种情形，归结为[复制与正下标的对角化](CrownActive.lean)、[下标 0 的对角化](CrownBranch.lean)、[可数极限的展开](CrownSolve.lean)等。这样便可处理上表中任意长度的阶梯。

对于 321 之后的部分，[Tail.fill](CrownTail.lean) 处理提升已证明的可数项的矩阵并接在后面的情形。[extend](CrownStage.lean) 利用该结论推广到接上满足深度 3 的 `Spire.Universal` 的森林的情形。

## 剩余范围

根据 [crown_partition](CrownCut.lean)，`First` 的剩余部分是大于 H 直至 000 111 210 310 的范围。要覆盖小于 SRO 的全域，还需证明其后的区间。
