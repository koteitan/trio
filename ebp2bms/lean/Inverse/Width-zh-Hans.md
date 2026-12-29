[← Back](../README.md) | [Chinese (Simplified)](Width-zh-Hans.md) | [Chinese (Traditional)](Width-zh-Hant.md) | [English](Width.md) | [Japanese](Width-ja.md) | [Korean](Width-ko.md)

# 秩的一致性与逆映射的全域性

[秩的基本性质](Rank-zh-Hans.md) | [原转换的范围](Shield-zh-Hans.md) | [上界的证明](WidthAgreement.lean) | [用基本序列判定](WidthClosure.lean)

由 [Common.complete_iff_agreement](WidthAgreement.lean)，以下两条等价。

1. 每个可数标准项在 ytosk 求值下恰有一个原像，所有标准矩阵都在逆映射的像中，且秩保持不变。
2. 若标准矩阵 M 与可数标准项 a 的秩相同，则 M 的 ytosk 值为 a。

对象矩阵限于小于 SRO 的范围。称第 2 条为 Agreement。第 2 条本身尚未证明。此前在 [Common.complete_iff](Common.lean) 中单独要求的序型上界可由第 2 条推出。

## 从哪里得到上界

记矩阵侧的序型为 H，项侧为 L。若 H 大于 L，则存在秩恰为 L 的标准矩阵 M。M 的所有展开结果 M[n] 的秩都小于 L，故根据 Agreement，M[n] 的秩等于其求值结果表示的序数。

这里使用 [Width.marker](WidthExpand.lean)。记 M 的长度为 m。

    W(x) = psi_x(0)
    k = m * (3 + 2*m) + 2 + 2*m
    evaluate(M[n]) < psi_0(W^(k+2)(1))

右侧上标为迭代次数。此不等式不依赖复制次数 n，既不假设求值下降，也不假设标准性。由于右侧是小于 L 的标准项，将各 M[n] 的秩加 1 后的上确界也小于 L。这与 M 的秩为 L 矛盾。反向的 L <= H 由 [Common.lower](Common.lean) 给出。

## 为什么与复制次数无关

[Width.depth](Width.lean) 是递归追踪和中各项下标时的最大层数。参数内部单独处理。标准化 sf 不增加这一层数。若所有列的下标 v 至多 k 层，则由 [deep](Width.lean)，包括求值结果的参数内部在内都至多 k+1 层。

- [WidthEdge](WidthEdge.lean) 将 v 的依赖目标分为父列、升级目标以及经衔接子列到达的孙列。只有读取孙列时才需给上限加 1。
- [WidthPrefix](WidthPrefix.lean) 通过依赖次序的下降限制返回不复制的开头部分的次数。
- [WidthGate](WidthGate.lean) 和 [WidthCopy](WidthCopy.lean) 处理平移各行值的复制。当新根的下标被祖先提升时，该祖先读取的孙列的第二个分量小于祖先的对应分量。这防止了深度随每次复制增加 1。
- [WidthHorizontal](WidthHorizontal.lean) 处理不平移的复制。只有升级时才会读取下一个副本。在原矩阵中，复制源的最后一个子列不是衔接子列。因此从根所读取的孙列无法以相同高度回到下一个根。

## 不使用序数的剩余命题

记 w 为 omega，W_i 为 psi_i(0)，U(x) 为 psi_w(x)。

    t = U(W_w + 1)
    c = psi_0(t + U(W_1))
    d = psi_1(t + W_2)

[Width.critical](WidthShape.lean) 判定 a 是否为大于 c 的单项 psi_0(b)，且 b 的所有加法单元是否都严格大于 d。若有首次不一致，必发生在通过此判定的项处。这是因为在首次不一致之前，参数的所有加法单元均不小于 d 的单项共尾地存在。若候选的最后一个加法单元不超过 d，则在去掉该单元的结果与候选之间不存在这样的单项。

根据 [Width.closure_iff](WidthClosure.lean)，以下命题等价于全域目标。

> 任取通过上述判定的可数标准项 a 和标准矩阵 M。若 a 的基本序列的每一项都可表示为某个字典序小于 M 的标准矩阵的值，则 a 也会作为某个不超过 M 的矩阵的值出现。

表示各基本序列项的矩阵可以分别选取，不限于 M 的直接展开结果。也无需假设原像的唯一性。
