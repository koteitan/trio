[← Back](../README.md) | [Chinese (Simplified)](Vault-zh-Hans.md) | [Chinese (Traditional)](Vault-zh-Hant.md) | [English](Vault.md) | [Japanese](Vault-ja.md) | [Korean](Vault-ko.md)

# 直至 Q 220 320 的秩保持性与全域的剩余条件

[上一区间](Crown-zh-Hans.md) | [秩与逆转换](VaultRiseCut.lean) | [全域的剩余条件](VaultIsolate.lean)

三位数字表示一列。矩阵的序取标准矩阵的字典序。

    Q = 000 111 210 210 110 221 320 300 411 510 510
    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    V(x) = psi_0(A + psi_1(B + x))

| 矩阵 | ytosk 的求值结果 |
|---|---|
| Q 210 321 310 420 530（上次） | V(psi_1(W_w + psi_1(W_3))) |
| Q 220 | V(W_2) |
| Q 220 310 300 | V(psi_2(W_1 + 1)) |
| Q 220 310 410 | V(psi_2(psi_1(W_1))) |
| Q 220 310 420 530 | V(psi_2(psi_1(W_3))) |
| Q 220 310 421 | V(psi_2(psi_1(W_w))) |
| Q 220 310 421 520 500 611 710 710 | V(psi_2(psi_1(B))) |
| Q 220 310 421 520 500 611 710 710 420 | V(psi_2(psi_1(B + W_2))) |
| Q 220 320 | V(psi_2(W_2)) |

不超过最后一行的**所有标准矩阵**上秩相等。[VaultRiseCut](VaultRiseCut.lean) 的命名空间为 Ytosk.Inverse.Vault.Replay.Rise。

- rank_all 表明秩保持，onto 表明通过前缀搜索可得到所有矩阵，exact 表明从 SRO 开始搜索会返回秩正确的矩阵。
- locate_iff_rank 将前缀搜索成功与秩相等联系起来。cofinal 给出区间内的共尾性。
- Index.Strip.rise_partition 将 [First](OmegaPartition-zh-Hans.md) 的下端提升到本次的上端。

## 对所有高度成立的性质

    R = 110 221 320 300 411 510 510 220 320
    D(k) = 在 SRO[k+1] 后附加 R
    t(0) = 1
    t(i+1) = W_(t(i))

由 [eval 和 unbounded_both](VaultRise.lean)，D(k) 的值是将 V(W_2) 外层的 A 替换为 t(k+2) 所得的项，D(k) 及其值在各自的全域中共尾。任给矩阵和项，都存在同时超过二者的 k。

[exact_start 和 exact_all](VaultMatch.lean) 证明了当 M 为 Q 220 320 或任意 D(k) 时下式成立。

    evaluate(M[i]) = evaluate(M)[n]  <=>  i = n+1

读取展开后的副本得到 J(x) = psi_1(B + psi_2(x)) 的迭代。[advance](VaultAdvance.lean) 还处理副本内嵌套同构结构的情况。

要证明直至 D(k) 的秩保持性，只需 SRO[k+1] 以下的秩保持性。这就是 [no_first_failure](VaultRise.lean)。仅凭共尾点列上的求值公式，尚无法推出相邻两点之间所有矩阵的秩保持性。

## 在高度 0 处一并读取一系列 211 列

P 以 000 111 开始，后接任意有限组，每组由 211 和一个矩阵组成。放置每个矩阵时将其第一分量增加 3。各矩阵及其值 x 组成的列表 L 满足 Groups.Placed 0 L，且假设待求值的整个矩阵为标准矩阵。

    s = w^(1 + w^x_1 + ... + w^x_r)
    H(x) = psi_0(psi_s(x))

| 矩阵 M | 值 | evaluate(M[i]) = evaluate(M)[n] 的充要条件 |
|---|---|---|
| [P 200](VaultLast.lean) | H(1) | i = n |
| [P 210](VaultTagCopies.lean) | H(W_1) | i = n+1 |

200 将从 111 开始的部分横向并列。即使各组的列表不同，[argument](VaultTape.lean) 仍将根的参数读作 W_s 的和。210 将 P 每次错开 2 层叠放。由 [insert](VaultTagLift.lean)，每叠一层就应用一次 H。

## 在任意高度跳过各组 211 之后

将 P 换为在 SRO[k] 后附加 111 和上述各组得到的矩阵。设 L 满足 Groups.Placed k L，且各行中求值的矩阵均为标准矩阵。s 同上。

    H = W_(W_(...W_s...))   （应用 W 共 k+1 次）
    b = 0  （k = 0）、H  （k > 0）
    F(x) = psi_0(b + psi_s(x))

| 矩阵 M | 值 | evaluate(M[i]) = evaluate(M)[n] |
|---|---|---|
| [P 111](VaultSlopeGap.lean) | psi_0(H + W_w) | 对所有 i, n 均不成立 |
| [P 200](VaultHighExact.lean) | F(1) | k = 0 时当且仅当 i = n，k > 0 时当且仅当 i = n+1 |
| [P 210](VaultHighDiag.lean) | F(W_1) | k = 0 时当且仅当 i = n+1。k > 0 时对所有 i, n 均不成立 |

即使不相等，也可证明共尾性。设 t = evaluate(M)，对所有 n 有下式。

    P 111          t[n+1] < evaluate(M[n+2]) < t[n+2]
    P 210, k > 0   t[n]   < evaluate(M[n+2]) < t[n+1]

这由 [111 的求值](VaultSlopeCap.lean) 和 [210 的迭代](VaultOrbit.lean) 得出。后者中，M[n+1] 的值为对 psi_0(H) 应用 n 次 F 所得的项。

## 取出 200 下方的矩阵

记仅将第一分量加 2 的操作为 lift。设 D = P ++ lift(M) 为标准矩阵，M 以 000 开始。另设 P 200 和 P 210 也为标准矩阵。

- 由 [Diag.earlier](VaultProjection.lean)，M 为标准矩阵，且存在 n 使 rank(M) <= rank((P 210)[n+1]) < rank(D)。
- 若小于 D 的矩阵都已通过验证，则对于 x = evaluate(M) 有 [x < F(x)](VaultOrbit.lean)。由 [insert](VaultForestRow.lean) 得 evaluate(D) = F(x)。M 的根数任意。
- 当 M 至少有两列时，若末列为 000 则 [evaluate(D[i]) = evaluate(D)[i]](VaultForestSucc.lean)，否则 [evaluate(D[i]) = F(evaluate(M[i]))](VaultForestLimit.lean)，对所有 i > 0 成立。后一情形使用 M 的共尾性。

[VaultEmbed](VaultEmbed.lean) 处理更一般的对角展开。若 E = A ++ [(d+1,1,0)] 为标准矩阵，且末列第二分量的父列为首列，则对空矩阵或以 000 开始的矩阵 M 有下式。

    A ++ liftBy(d+1, M) 为标准矩阵  <=>  M 为标准矩阵且 M < E

此映射在 E 以下保序，严格增大 M 的秩，且像仍在 E 以下。当 M 为末列不等于 000 的极限时，该映射与所有展开可交换。至此未使用关于翻译映射的假设。

## 从中间的 111 开始重新读取

设 A 为任意非空单根前缀，B 为 111 后接一系列 211 组的部分。若 A 的末列引用 B 首列的下标，则 A 的求值也会变化。即便如此，由 [Side.initial_eq](VaultJointEq.lean)，只要固定所引用的下标 s，之前各列对根的贡献 b 就保持不变。令 F(x) = psi_0(b + psi_s(x))。

对于首个不一致处的候选矩阵，[Free.test](VaultFreeTest.lean)、[Free.Cap.test](VaultFreeCut.lean)、[Joint.test](VaultJointTest.lean) 除了检查 A、B 的形状，还检查各组矩阵是否为小于原矩阵的标准矩阵，以及所需项的标准性等。若这些前提成立，便可排除以下候选矩阵。

- A B lift(M) 且 M 非空的情况。值为 F(evaluate(M))。[Free.bounds](VaultFreeSteps.lean) 和 [Joint.bounds](VaultJointSteps.lean) 从 M 的基本序列推出共尾性。M 可有多个根。
- D = A B 210 的情况。值为 F(W_1)。若 A 未引用 B 的首列，则 [evaluate(D[i+1]) = evaluate(D)[i]](VaultFreeSeries.lean)。若有引用，则 [evaluate(D)[i] < evaluate(D[i+2]) < evaluate(D)[i+1]](VaultJointSeries.lean)。

[VaultChecks](VaultChecks.lean) 检查了 A 为 000 111 211 200 和 000 111 211 210 的情况。两者均在开头的连续区间之外。检查的是应用上述一般定理所需的条件，包含这些矩阵的整个区间的秩保持性尚未证明。

## 展开第二分量为正、第三分量为 0 的末列

此处假设标准矩阵 M 中除首列外各列的第一分量均为正。列号从 0 开始。记末列 p 的第二分量的父列为 r。

### 复制起点为首列时

设 M = P (d+1,1,0) 且 r = 0。F(x) 是将 P (d+1,0,0) 末列的 o 值固定为 x 后对首列求值的 [applyAt](VaultSocketRun.lean)。[代入](VaultSocketTree.lean) 表明，对任意非空单根标准矩阵 B，将其第一分量增加 d+1 后接到 P 末尾，若所得矩阵为标准矩阵，则其值为 F(evaluate(B))。

    evaluate(M)      = F(W_1)
    evaluate(M[n+1]) = F^n(evaluate(P))

[展开前](VaultSocketLimit.lean) 和 [展开后](VaultSocketOrbit.lean) 的公式均未假设秩保持性。若 [Path.found](VaultSocketTest.lean) 为真，则进一步对所有 n 有下式。

    evaluate(M)[n] <= evaluate(M[n+2]) < evaluate(M)

判定时检查从末列往根的方向上发生变化的子列的贡献，以及[规范化的条件](VaultSocketFrame.lean)。已证明[从首项开始的所有迭代均可使用这些条件](VaultSocketRead.lean)。

### 复制起点为任意列时

无论 r 为 0 还是正数，均可用 [Case.orbit](VaultPivotRead.lean)。记将 M 末列的 o 值固定为 x 后第 i 列的值为 F_i(x)。s 为 M[2] 中第 r 列的 o 值。

    o(M[n+2],r)      = F_r^n(s)
    evaluate(M[n+3]) = F_0(F_r^n(s))

根据[依赖关系的顺序](VaultPivotOrder.lean)，可先完成不依赖末列的计算和后续副本内的计算。由[这两部分的方程](VaultPivotSplice.lean)，复制次数增加一次后第 p 列的值等于原第 r 列的值。此迭代公式也未假设秩保持性或项的标准性。

若 [Trace.found](VaultPivotTest.lean) 为真，则利用对角化的位置和对首项的检查，[对所有 n](VaultPivotCover.lean) 可推出下式。

    evaluate(M)[n] <= evaluate(M[n+3]) < evaluate(M)

此判定处理值的变化从子列传向父列、途中下标保持不变的情况。判定为假也未必意味着共尾性不成立。

对于[规范化使迭代位置前进一位的情况](VaultPivotAdvance.lean)，也逐列计数。[实例](VaultPivotExamples.lean) 包括复制起点不是首列的情况。

## 末列为 (d,0,0) 且 d 为正时

记末列在第 0 行的父列为 r，末列的位置为 r+L。M[n] 中有 n 个长度为 L 的块横向并列。以下假设 n >= 2。

- [各副本的根的值](VaultFlatValues.lean) 除最后一个外均为同一个项 u。只有最后一个是删去原矩阵末列后算出的值 v。
- 原来的 r 计入父列的和时，[第二个及以后的副本](VaultFlatCount.lean) 全部计入和。仅当第一个副本是升级的目标且去掉末列后成为 topped 时，才不计第一个。在此情况下计入的个数 k 为 n-1，其他情况为 n。
- 这些公式适用于原求值满足 [Good3](VaultFlat.lean) 的标准矩阵。下面的判定也检查这一条件。

设 x = evaluate(M)，y = evaluate(M[n])。

| 判定为真的情况 | 结论 | 例 |
|---|---|---|
| [Horizontal.found](VaultFlatTest.lean)，v = u | y = x[k] | [000 111 210 320 400 等](VaultFlatExamples.lean) |
| [Horizontal.Short.found](VaultShortTest.lean)，v 小于 u 且 [smaller](VaultShort.lean) 为真 | x[k-1] <= y < x[k] | [000 111 210 300 等](VaultShortExamples.lean) |
| [Horizontal.Delay.found](VaultDelay.lean)，v = u 且首个贡献在规范化时被吸收，k >= 2 | y = x[k-1] | [000 111 210 320 300 等](VaultDelayExamples.lean) |

三者均为单根标准矩阵 M 上的充分条件。第一种判定利用基本序列的第一项确认[规范化时分割参数的位置](VaultFlatSplit.lean)，再推广到任意正下标。第二种判定借助 Buchholz 的关系 Lhd 加强[副本之和](VaultShortSum.lean) 的上界。由此可知，替换父列的参数后仍得到标准项，因而[可将上下界传递到根](VaultShortRead.lean)。

## 在第三行只复制一列时

若 M 的最后两列为 (d,e,0) (d+1,e+1,1)，则 [M[n+2] 的尾部](VaultLadder.lean) 由从 i = 0 到 n+1 的 (d+i,e+i,0) 依次排列而成。记第一个位置为 r，M[2] 中 r 的下标为 V。

[Ladder.found](VaultLadderTest.lean) 将 V 分成无穷部分 B 和有限部分 k，检查 V = B+k 及路径上的规范化等条件。对单根标准矩阵 M，若判定为真，则对所有 n 有下式。

    o(M[n+2],r)      = psi_V(W_(V+n+1))
    evaluate(M[n+2]) = evaluate(M)[k+n+1]

在[尾部的计算](VaultLadderTerms.lean)中，下标逐一递增的中间各项会在规范化时消失。[开头部分的计算](VaultLadderPrefix.lean)可限制在两个副本内。用 [Case.exact](VaultLadderRead.lean) 将两者连接起来。

[例子](VaultLadderExamples.lean) 中，000 111 210 321 对应 k = 0，000 111 210 321 320 431 对应 k = 1。

还有[不假设判定通过的公式](VaultLadderOrbit.lean)。令 s(v) = sf(v+1)、C(v,0) = sf(W_v)、C(v,n+1) = sf(psi_v(sumN([C(s(v),n)])))，则将 M[2] 末列的输出设为 C(s(V),n) 后对首列重新求值，得到 evaluate(M[n+2])。

## 在第三行复制任意长度时

记末列的位置为 p，第 2 行的父列为 r，L = p-r。下标从 0 开始。D 为 M[2] 的前 p+1 列。F_i(x) 为把 D 末列的 o 值设为 x 后重新求出的第 i 列的值。

- 由 [Case.value](VaultThirdCut.lean)，对单根标准矩阵 M，当 n >= 2 时有 evaluate(M[n]) = F_0(o(M[n],p))。
- 由 [Case.common](VaultThirdFixed.lean)，M[n] 中 r 和 p 的下标 V, V' 在 n >= 2 时不变。
- 若 M[n] 的求值满足 Good3，则由 [Case.copied](VaultThirdCopy.lean) 可从 x = o(M[n],p) 得到下一个值。

      o(M[n+1],p) = shO(V,V',F_r(x))

[Case.step_iff](VaultThirdOrbit.lean) 将下一个 Good3 归结为检查 D 中 p 之前的列。若 r = 0 且 D 的末列是首列的直接子列，则[其他子列的贡献](VaultThirdDirect.lean)固定。[Root.loop](VaultThirdLoop.lean) 利用其和与新子列的贡献，同时归纳证明 Good3 及值的公式。

| 充分条件 | n >= 0 时的结论 | [例](VaultThirdExamples.lean) |
|---|---|---|
| [High.found](VaultThirdTest.lean) | x[n+1] < evaluate(M[n+2]) < x[n+2] | 000 111 210 300 111 |
| [Moving.found](VaultThirdExact.lean) | evaluate(M[n+2]) = x[n+2] | 000 111 210 210 111 |

这里 x = evaluate(M)。上行的 x 为 psi_0(b + W_w)，展开后为 [psi_0(b + psi_(n+1)(b))](VaultThirdHigh.lean)。下行中，[变化的 W_w 位于和或 psi 的参数内部](VaultThirdMoving.lean)。

### 复制起点位于中间时

已取消 r 为 0 的限制。以下判定给出单根标准矩阵的充分条件。它们均从 M[2] 出发，同时对所有 n 证明 M[n+2] 的 Good3。

- [Rising](VaultRisingRoute.lean) 处理 V' = V+1 的情况。设 V 的有限部分为 l。令 k = l+n+1，则 x[k] <= evaluate(M[n+2]) < x[k+1]。例如 [000 111 210 321 321](VaultRisingExamples.lean) 中下标按 w+1, w+2, ... 递增。利用[规范化时取出的和的首段在区间内不变的条件](VaultRisingSplit.lean)，在父列处也保持上下界。
- [Stride](VaultStrideTest.lean) 也处理 r 与末列之间夹有其他父列的情况。存在固定的 k，使得对所有 n 有 evaluate(M[n+2]) = x[k+n+2]。例如 [000 111 211 111 211](VaultStrideExamples.lean) 中 k = 0，000 111 211 111 210 321 421 中 k = 1。

Stride 的思路是利用末列下标 s 的基本序列每次加上一个固定的项来前进。[Jump.next](VaultStride.lean) 从 s[k+1] = V' 出发，给出替换 shf(V,V',s[k+n+1]) 恰为 s[k+n+2] 的条件。将其依次提升到[外围的和或 psi](VaultStrideMove.lean)、[各列的求值](VaultStridePath.lean)、[整个矩阵的求值](VaultStrideRoute.lean)。

### 最后一个副本及其父列的下标变化时

- 在第 0 行，[Layers](VaultLayersTest.lean) 处理最后一个副本的输出 X 小于中间副本的情况。若第一个副本不计入和，则 i 为 m-1，否则为 m。当 m >= 4 时，对判定所用的 d 令 k = i-2+d，则 x[k] <= evaluate(M[m]) < x[k+1]。判定尝试 d = 1 和 d = 0。包括[第一个副本在规范化时消失的情况](VaultLayersFirst.lean)和[最后一个副本影响多个父列的情况](VaultLayersPass.lean)。
- 在第 0 行，若复制起点是用于计算下标的叶子，则在 [Bumps](VaultBumpTest.lean) 的条件下，当 m >= 2 时有 evaluate(M[m]) = x[m+1]。例如 [000 111 211 300 111 211 300](VaultBumpExamples.lean) 中父列的下标为 w^(m+1)。[每个副本的贡献](VaultBumpCopy.lean) 对父列的指数为 1，对父列的和为 0。
- 在第 1 行，[Raised](VaultPowerTest.lean) 可用于 [000 111 211 310 110 221 321 420](VaultLayersExamples.lean) 这样的例子。[对所有迭代证明](VaultPower.lean)随复制而变化的值 X 满足 w^X = X，并[在中间各列的下标中也代入 X](VaultPowerPlug.lean)。[Orbit.series](VaultPowerOrbit.lean) 证明了迭代编号为 n*(k+1)+i 的一般情形下的共尾性。
- 第 2 行的 Rising 允许第一个副本的参数 c 和固定部分 b 满足 c <= b。[000 111 210 321 410 321](VaultLayersExamples.lean) 是 c < b 的例子。

## 用固定的矩阵读取三种展开

[Recurrence.formula](VaultRecurrence.lean) 中，设 M 为单根标准矩阵，末列既非 000 也非 100。n 为任意自然数。未假设 Good3 或秩保持性。

    sequence(M,n) = evaluate(M[n+3])

计算 sequence 只需矩阵 M 和至多用三个副本构成的矩阵。随 n 改变的是计入和的次数或项的迭代次数。

- 第 0 行的展开见 [Weighted.Case.formula](VaultWeightedFormula.lean)。在 M[3] 中，在父列的子列列表中读取中间副本的根 n+1 次。下标计算引用同一列表时也这样做。将[子列的对应](VaultWeightedKids.lean)与[升级的对应](VaultWeightedLink.lean)结合起来应用于[求值方程](VaultWeighted.lean)。也[考虑了](VaultWeightedRoot.lean)第一个副本不计入和的情况。
- 第 1 行的展开见上文的 [Pivot.Case.orbit](VaultPivotRead.lean)。
- 第 2 行的展开将下标保留为变量 v。[Block.formula](VaultThirdUnconditional.lean) 使用下式。

      G(0,v)   = finishAt(v)
      G(i+1,v) = combine(v,G(i,next(v)))
      sequence(M,n) = F_0(G(n+1,V'))

  finishAt 是在 M[1] 中将 r 的下标设为 v 所求出的 r 的输出。next 是在 M[2] 中将 r 的下标设为 v 所求出的 p 的下标。combine(v,y) 是在 M[2] 中进一步将 p 的输出设为 y 所求出的 r 的输出。[next 不依赖 y](VaultThirdBoundary.lean)。这里用到[去掉一个副本时的方程](VaultThirdBlock.lean)和[副本之前的下标相等性](VaultThirdGlue.lean)。

## 与全域命题等价的上确界条件

在 [Recurrence.complete_iff_layers](VaultLayersCases.lean) 中，全域命题等价于下述条件。M 限定为长度至少为 2、不含 100 且 outsideLayers 为真的单根标准矩阵。

> evaluate(M) 为标准项，且对任意标准项 y 有下式。
>
>     y < evaluate(M)  <=>  存在 n 使 y < sequence(M,n)

考虑首个不一致处时，由所有更小矩阵的正确性还可推出 sequence(M,n) 的各项为标准项且严格递增。剩余问题是该序列的上确界是否等于原求值结果。


[Rise.complete_iff_outsideLayers](VaultLayersCases.lean) 证明了 [Complete](Forest.lean) 与以下命题等价。

> 对任意使 outsideLayers M 为真的 M 和任意自然数 n，存在 j >= n+2，使 evaluate(M) 为标准项且 evaluate(M)[n] <= evaluate(M[j]) < evaluate(M)。

给出 M, n, j 后即可计算[判定结果](VaultCheck.lean)。对所有 n 都存在 j 这一点尚未证明。

假设存在首个不一致处，可推出[候选的形状](VaultCases.lean)和[前缀的限制](VaultGuard.lean)。[rest](VaultTail.lean) 是跳过 SRO[k] 后的剩余部分，若紧接着有 111，则还跳过该列及各组 211。只剩此部分大于 R 且[至少有两列](VaultWide.lean)的情况。由 [back](VaultReturn.lean)，若剩余部分以 200 开始，则第一分量会在其后回到 1。

## 有限枚举与首个不一致处

[Sweep.list](VaultSweep.lean) 从前缀出发枚举长度不超过 n、不含 100 的单根标准矩阵。[mem_iff](VaultSweepExact.lean) 证明枚举无遗漏。[remain](VaultSweepCases.lean) 是根据候选形状和已知的充分条件筛选后的列表。

对长度不超过 8 的矩阵运行 remain，仅得到以下一项。

    000 111 211 300 210 111 211 300

[Carrier](VaultCarrier.lean) 处理第 5 列的下标变化通过升级传到第 4 列的情形。此例中 M[n] 的第 5 列和第 4 列的下标均为 w^(n+1)。实际使用下标的列可以不同于复制起点的父列。[refined](VaultSweepRefined.lean) 进一步排除[这一情况](VaultCarrierTest.lean)。长度上限 8 是运行枚举得出的结果。

[obstruction_iff](VaultObstruction.lean) 证明全域命题失败等价于存在发生下列情况之一的候选。在此候选处，所有更小的标准矩阵都正确，且 sequence(M,n) 的各项为标准项且严格递增。

1. evaluate(M) 不是标准项。
2. 存在 n 使 evaluate(M) <= sequence(M,n)。
3. 存在标准项 y < evaluate(M)，对所有 n 有 sequence(M,n) < y。

## 消除第 0 行与第 1 行的比较条件

p 为末列的列号，r 为复制起点，o(i) 为第 i 列的输出，v(i) 为其下标。Good3 指所有列的 o 和 v 都为标准项，且每个父列计入和的子列的输出从左到右单调不增。

[Truncation.erase](VaultTruncateApply.lean) 处理从标准矩阵 M 删去末列得到的矩阵 T。若 M 满足 Good3 且 T 的所有列的 o 均为标准项，则 T 也满足 Good3，且对保留的每一列 i，

    o_T(i) <= o_M(i)    v_T(i) <= v_M(i)

上式成立。按调用顺序对[下标的计算](VaultTruncateSub.lean)和[输出的计算](VaultTruncate.lean)作同时归纳证明。T 中计入的子列为 M 中计入的子列的首段，在 T 中最后计入的子列之前，输出相等。若最后一个子列的下标变化，则该子列在 T 中的参数为 0。

令 x = evaluate(M)。当单根标准矩阵 M 满足 Good3 且 T 的输出全为标准项时，[两行的 sandwich](VaultLowerRows.lean) 给出以下结果。

- 在第 0 行，若 r > 0 且 M[k+3] 满足 Good3，则 x[k+1] <= evaluate(M[k+3]) <= x。比较中间副本与最后一个副本，得到[父列输出](VaultLocalCounted.lean)的上界。若影响下标，则分为[父列](VaultLocalParent.lean)与[祖父列](VaultLocalGrand.lean)两种情况，归结为[删去末列时的和](VaultLocalDrop.lean)。
- 在第 1 行，若对 0 <= m <= k 的每个 m，M[m+3] 所有列的输出均为标准项，则 x[k] <= evaluate(M[k+3]) <= x。从[最初的比较](VaultTruncateApply.lean)开始保持[上界](VaultLocalCap.lean)。[复制起点处的对角迭代](VaultLocalDiagonal.lean)给出下界。

右端允许取等号。对于首个不一致处，由于展开后的值严格递增，可用更靠后的展开的上界得到严格不等式。这正是 [obstruction_misses](VaultLocalTest.lean) 的论证。

## 足以推出全域结果的两个命题

在 [complete_of_good](VaultIsolate.lean) 中，由以下两个命题可推出全域的秩保持性和逆转换。

1. 所有标准矩阵均满足 Good3。
2. 对 refined 中剩余的第 2 行候选 M，存在任意大的 n 使得对某个 s >= 0 有下式。

       X = o_M(r)
       fsD(X,natT(n+1)) <= o_{M[s+n+3]}(r) <= X

fsD 是指定对角化所用项的基本序列运算。利用[复制起点的参数是极限](VaultUpperRow.lean)和[r 左侧参与求值的列](VaultLocalCut.lean)，[将此上下界传到根](VaultLocalPropagate.lean)。在 [complete_of_regular](VaultIsolate.lean) 中可将假设 1 限制在候选及其展开结果等。两者为充分条件，在全域上均尚未证明。

## 在第 2 行按末列的父列分类

以下假设候选 M 和所有 M[n+1] 均满足 Good3。p = r+L 为末列，其第 2 行的父列为 r，第 0 行的父列为 q。令 V = v_M(r)、X = o_M(r)。

- q = r，且无升级指向末列。[CountedRoot.bounds](VaultCountedBounds.lean) 对所有 k 证明 fsD(X,natT(k)) < o_{M[k+2]}(r) < X。利用[删去最后一个子列的不等式](VaultBeforeLast.lean)与[初值的估计](VaultCountedSeed.lean)后，对[迭代公式](VaultCountedForm.lean)应用[上界](VaultFixedLimit.lean)。
- q = r，且从 p-1 升级到 p。由 [Upgrade.orbit 和 bound](VaultUpgradeBounds.lean)，对 M[1] 中 r 的参数应用 m 次 sh(V,V+1)，就得到 M[m+1] 中的参数。若 k <= m+1，则 fsD(X,natT(k)) <= o_{M[m+1]}(r) <= X。
- 若 q != r，则在第 0 行中 q 的父列为 r，p 为 q 的 bump。若 r 的和计入 q，且 q 之前的参数 B 在 sh(V,S) 下不变，则 [Middle.bounds](VaultMiddleBounds.lean) 给出与第一种情况相同的严格上下界。S 为 M[2] 中 q 的下标。

[Thin.Basic 和 Thin.Context](VaultThin.lean) 仅用矩阵结构、求值的一致性、Good3、求值顺序以及删去一列的不等式。[replay](VaultReplayProof.lean) 替换 Ytosk 现有证明项和命题中的常量，每次都作为新定理由内核检查。对于原有的较强假设中无法以这种方式使用的部分，给出了[另一个证明](VaultThinMiddle.lean)。

[complete_of_gaps](VaultNarrowRoot.lean) 将第 2 行的比较条件限制到 [Gate.Missing](VaultGate.lean)。剩余的是 q != r 且以下二者之一成立的情况。

1. 从 q-1 升级到 q，r 的和不计入 q。
2. 计入 q，但 B 不保持不变，UpgSibV 也不成立，且在 q 之前有未计入的子列 d 满足 v_M(d) <= S。

若有反例，它必定满足这些条件。满足这些条件的矩阵未必真是反例。

## q != r 时的共同递推式

无论是否计入 q，设 M 和 M[n] (n >= 2) 满足 Good3。设 G 为将 q 的各个 bump 除末列 p 外的贡献加到 1 上得到的和，S = V + w^G。记 M[n] 中 r 的输出的参数为 X_n。

    o_{M[n]}(r) = psi_V(X_n)
    X_(n+1) = sh(V,S,X_n)
    o_{M[k+2]}(r) = psi_V(sh(V,S)^k(X_2))

考察[展开后的父列和子列](VaultIndirectLayout.lean)可知，在 M[n] 中 r 最后计入的子列为 q，q 计入的子列仅有 p。由[下标的计算](VaultIndirectLevels.lean)，r 的下标为 V，q 和 p 的下标均为 S。r 在 q 之前计入的各子列的输出不依赖 n。

记仅由这些子列构成的参数为 B。[X_n 大于 B，且所有加数均不小于 psi_S(0)](VaultIndirectFrame.lean)。故 sh(V,S,X_n) 的加数均不小于 psi_(S+1)(0)。因此在 q 和 r 两处规范化的结果都是 sh(V,S,X_n) 本身。[Indirect.orbit](VaultIndirectOrbit.lean) 是将此递推式应用于任意 k 的定理。

### 用有限个项比较所有 k

[Indirect.test](VaultIndirectTest.lean) 将 o_M(r) 的参数与 X_2 配对，[沿右端追踪](VaultIndirectRoute.lean)。

- 若为和，则确认首个加数相等且在 sh(V,S) 下不变，再比较剩余部分。
- 进入 psi_a 的参数时，确认下标 a 相等，且 V < a 和 shf(V,S,a) = a 成立。
- 若原项为 psi_U(0)，U = V + w^(G+1)，则只需另一项开头的下标 t 为标准项且 V < t < U。
- 若原项为 psi_A(0)，另一项开头的下标 D 为标准项且 V < lev(D)，则可用同一规则比较 A 和 D 的内部。在此范围内 shf 与 sh 相等，反复迭代也不会超出此范围。在[例](VaultIndirectExamples.lean)中的 000 111 211 310 111 211 上，此规则使比较深入下标一层。

此判定通过时，由 [Route.bounds](VaultIndirectSandwich.lean) 可对所有 k

    fsD(o_M(r),natT(k)) < o_{M[k+2]}(r) < o_M(r)

推出上式。[complete_of_finite_tests](VaultRouteGap.lean) 给出全域的充分条件，即所有标准矩阵均满足 Good3，且在其余矩阵上此判定均成功。每个矩阵的判定是有限的，但矩阵长度没有上限。仅凭判定失败还不能得到反例。

## Good3 归纳法中考察的位置

[Sound](VaultExtensionSound.lean) 是 Good3 与 FrameOT 的组合。FrameOT 要求从左到右将子列计入和的每一步中，父列的项也都是标准形。这比 Good3 的假设更强。

记 M 的末列列号为 p，令 T = M.take p。设 T 满足 Sound，M 中首次出现问题的父列为 i。“首次”按[求值时的调用顺序](VaultExtensionSound.lean)衡量。i 的下标和 i 所计入的子列的值已经是标准项。

- 由 [Data.agree](VaultExtension.lean)，不受添加末列影响的计算在 T 和 M 中相同。此处无需 M 的 Good3。
- 若计入[新的末列 p](VaultReadyLeaf.lean) 本身，则 p 不会破坏父列的标准形，且[不超过之前任何兄弟列的输出](VaultReadySibling.lean)。
- i 计入的子列 j 中，可能需要检查的仅限 [Candidate](VaultExtensionEdges.lean) 中的两类。两类均有 j < p。
  1. T 中未计入而 M 中新计入的 j。它是 p 在第 0 行的父列，也是 i 最后计入的子列。
  2. T 中也计入且值发生变化的 j。M 中在 j 之后计入的子列至多一个。

[Probe](VaultReady.lean) 检查以下两点。

1. 若 j 左侧紧邻的计入子列为 a，则 o_M(j) <= o_M(a)。对于已计入的子列，仅需检查[值增大的情况](VaultExtensionPair.lean)。
2. v_M(i) < v_M(j) 时的[分量上界](VaultExtensionSafe.lean)。记 j 的输出为 psi_s(y)，父列刚计入 j 后的参数为 D。要求在父列下标的层级上看到的 y 的所有分量均不超过 D，且当 D != y 时，s 的所有分量也均不超过 D。

[all_sound](VaultReadyScan.lean) 证明了所有标准矩阵上的 Sound 与此归纳法的局部条件 Scan 等价。[complete_of_scan](VaultReadyScan.lean) 假设 Scan 及 RootGap 中剩余矩阵上的 Indirect.test 成功，给出全域的结论。两个假设在全域上的证明都还有待完成。

## 添加末列时追踪分量

在 [Review](VaultWalkReview.lean) 中，对于先于父列 i 计算的父列，也将子列输出的顺序纳入归纳假设。此外，即使在规范化时下标 s 消失的 D = y 情形，也要求 s 的分量不超过 D。将加上此条件后的性质记为 [Valid](VaultWalkBound.lean)。review_iff 证明的是所有标准矩阵上的 Valid 与 Review 等价。

### 新计入和的列

设第 j 列的下标是从 j-1 升级的目标。计入 j 时，记上一个计入的兄弟列为 d。

1. [previous](VaultWalkPath.lean) 证明了 d 的存在，以及从 o(d) 的计算沿最后一项贡献追踪至 v(j) 的计算的路径的存在。若紧邻的前一个兄弟列未计入，则退回到使用该兄弟列下标的前一棵子树。途中跳过的兄弟列个数无上限。
2. [guard](VaultWalkGuard.lean) 保持第 1 行的祖先关系，[through_bump](VaultWalkBump.lean) 保持用于下标的最后一个孙列的分量。由 [carry](VaultWalkCarry.lean)，从父列 i 可见的 v(j) 的分量包含在 d 的输出的参数中，或在参数为 0 时包含在下标中。
3. [stored](VaultWalkStored.lean) 证明这些分量都包含在父列计入 j 之前的参数 B 中。这里仅需对左侧各子列和已计算的父列施加顺序条件。

对于 T 中未计入而 M 中首次计入的 j < p，[j 是此升级的目标，且 j 计入的子列集合为空或仅含 p](VaultWalkFresh.lean)。[j 的参数的分量只能是 0](VaultWalkZero.lean)。因此若在 B 处父列为标准形，则由 [fresh_bound](VaultWalkRisk.lean)，j 的两个分量条件都成立。**还需另外与兄弟列比较顺序**。

### 先前已计入的列

[grow](VaultWalkGrowth.lean) 证明在 i 的输出之前调用的下标和输出不会因添加末列而减小。无需使用整个 M 的 Good3。这里对[下标的比较](VaultWalkSub.lean)和[最后计入的子列的比较](VaultWalkMove.lean)作同时归纳。

由 [Risk](VaultWalkRisk.lean) 与 [split_risk](VaultWalkSplit.lean) 可知，若分量的不等式首次失效，则在 T 中计入的 j 的输出严格增大，且发生以下情况之一。令 a = v_M(i)、s = v_M(j)、o_M(j) = psi_s(y)，D 为刚计入 j 后的参数，并设 a < s。

- **下标增大**。在 T 中，j 为 topped，即没有子列或最后一个子列为 bump。s 增大，没有从 j-1 到 j 的升级，且 j 的第 2 行非零或 j 自身被升级到另一列。超过 D 的分量在 s 中。[此时参数](VaultWalkTop.lean)的分量不超过 1 或为 s 的分量。
- **下标不变**。在 T 中，j 不是 topped。超过 D 的分量在 y 中从层级 a 可见，但从层级 s 不可见。它既不是 s 的分量，也不是 T 中 j 的参数的分量。由 [advance](VaultWalkBound.lean) 的比较，原有分量仍满足上界。

合并 [holds](VaultWalkList.lean) 和 [complete_of_review](VaultWalkReview.lean) 后，全域剩余的充分条件为兄弟列的比较 Pairs、排除上述两种失败的 Clear 以及第 2 行的 RootGap 上 Indirect.test 的成功。三者在全域上的证明都还有待完成。

### 所有标准矩阵上的充要条件

[good_iff](VaultWalkRecover.lean) 证明了所有标准矩阵上 Good3 与 Review 等价。

- 由 [retained](VaultWalkRetained.lean)，若变化的下标的某个分量超出上界，则规范化不会消去该下标。[regular](VaultWalkRegular.lean) 给出全域上 Sound 与 Review 的等价性。
- [recover](VaultWalkRecover.lean) 恢复计入 j 之前父列的标准性。若 j 先前已计入，则在 T 中使用同一个和。若 j 为新计入的列，则它是最后一个子列。若之前的和 B 非空，则 y < o(j) <= B 成立，不发生改写，B 成为最终参数的首段。假设全域的 Good3，按长度归纳得到全域的 Sound。

### 兄弟列的下标和输出

[Twins](VaultWalkAnchor.lean) 是以下条件。若第 0 行父列相同的两个连续子列的列值相同，第 1 行大于父列且第 2 行为 1，则右侧下标不大于左侧下标。比较也包括未计入和的子列。将所有标准矩阵上的 Twins 称为 Matching。**Matching 本身尚未证明**。

- [different](VaultWalkColumns.lean) 证明，当计入的子列的列值不同时，除右侧子列 j 引用 j+1 的情况外，右侧下标小于左侧下标。这里不需要 Twins。
- [next_le](VaultWalkForward.lean) 使用 j+1 的前一个兄弟列，由 Twins 也能处理引用 j+1 的情况。[subs](VaultWalkTwins.lean) 导出计入的子列的下标单调不增。对于新计入的子列，由 [fresh_pair](VaultWalkTie.lean)，即使下标相等，输出的顺序也得以保持。
- 因此 [Ties](VaultWalkPairs.lean) 仅需在先前已计入的右侧子列的输出增大、列值和下标均相等、且右侧子列的和非空时比较参数。
- [complete_of_twins](VaultWalkReduce.lean) 由 Matching、局部的 Ties 和 Clear、HiddenTest 给出全域结论。在 Good3 下可从 Twins 得到 UpgSibV，因而可排除第 2 行的 RootGap 中计入 q 的情况。HiddenTest 指未计入 q 时 Indirect.test 成功。

### 下标一侧超出上界时的推论

以下假设 Twins。设父列 i 计入 j，且 a = v(i) < s = v(j)。

1. [narrow](VaultWalkNarrow.lean) 对第 1 行大于父列且第 2 行为 1 的列的下标证明，其开头的层级不超过父列的下标，若超过，则该下标形如 W_t，从高于父列的层级可见的分量仅有 0。[低孙列](VaultWalkLow.lean)的下标不超过父列的下标，[高孙列](VaultWalkHigh.lean)则为最后一个叶子。若有高项，则[吸收之前的低项](VaultWalkLevel.lean)。
2. 由 [right 和 risk_row](VaultWalkRight.lean)，升级到 j+1 时从 a 可见的 s 的分量仅有 0，而 InIndex 情形下 j 的第 1 行大于 i 的第 1 行，且第 2 行为 1。
3. [excess_omega](VaultWalkExcess.lean) 证明，当 D 的所有加数都大于幂的参数时，若幂中有不小于 D 的分量，则参数中也有不小于 D 的分量。用 [from_grand](VaultWalkGrand.lean) 追溯至 bump 的子列的输出。若为高叶子，则用 [relay](VaultWalkRelay.lean) 转到右侧兄弟列的下标，降低计算次序。
4. 由 [index_return](VaultWalkStrict.lean)，若 InIndex 中超出上界，则存在 j 或其右侧的兄弟列 q、相应的 bump 子列 d 和 d 的子列 k，使 v(k) = a 且 psi_a(D) < o(k)。若取等号则与 k 的输出的标准性矛盾。

### 参数一侧也归结为同一比较

[Hidden](VaultWalkHidden.lean) 描述从层级 a 可见但从层级 s 不可见的大分量的来源。条件是在从层级 a 可见的位置存在下标不小于 a 且小于 s、参数不小于 D 的 psi。利用 D 的各加数均不小于 W_s，反向追踪[和与规范化](VaultWalkPieces.lean)、[幂](VaultWalkPower.lean)和[求值调用](VaultWalkSources.lean)。

从 j 向下，仅在第 1 行大于 i 的第 1 行时继续。j 的 bump 下方单独处理。此范围内[有子列的列的下标均不小于 s](VaultWalkFloor.lean)。因此该列自身不会生成上述 psi。转到右侧兄弟列的下标时，使用下标一侧的结果。[第 1 行首次不超过 i 的第 1 行的列](VaultWalkExit.lean)的下标不超过 a。要在那里看到大分量，下标必须等于 a。

由 [trace](VaultWalkTrace.lean) 和 [both](VaultWalkBoth.lean)，两种失败均可推出存在满足以下条件的列 k。

- 它是 j 下方第 1 行首次回到不超过 i 的第 1 行的列，或是在 j 右侧兄弟列的 bump 正下方回到该范围的列。精确位置由 [Reentry](VaultWalkBack.lean) 指定。
- 它先于 i 的输出计算，且 v(k) = a、o(k) > psi_a(D)。

[complete_of_returns](VaultWalkCriterion.lean) 将全域的充分条件归纳为 Matching、Comparisons、HiddenTest。Comparisons 包括 Ties 和要求上述位置的 k 满足 o(k) <= psi_a(D) 的 ReturnBound。ReturnBound 未包含存在超出上界的分量这一假设。尚未证明此条件的必要性。

### 无需反复计算即可比较展开后的列

以下仅讨论第 2 行中 r 不计入 q 的情况。p 为末列位置，q 为 p 的第 0 行父列，r 为 p 的第 2 行父列且不同于 q。下标从 0 开始。

    P = M[2] 的前 |M| 列
    V = v_M(r)
    G = 1 与 q 在 p 之前各子列的 bumpTerm 之和
    S = V + w^G
    X = M 中 r 的输出 psi_V(X) 的参数
    B = P 中 r 计完 q 之前的子列时的参数
    Y = M[2] 中 r 的输出 psi_V(Y) 的参数

[原来的 q 的下标](VaultSeedTarget.lean) 为 V + w^(G+1)，[P 中 q 的下标](VaultSeedLower.lean) 为 S。
[Seed](VaultSeedSound.lean) 是 X 与 B 之间的 Route。仅需与原矩阵长度相同的矩阵即可描述。

- [prefix_le](VaultSeedPrefix.lean) 证明了 M[1] 中的参数不超过 B。若 B 不为 0，则由 [pair](VaultSeedPair.lean)，Y 不超过 B 的移位结果或形如在 B 后附加尾部。前一种情况用 B 移位 k 次和 k+1 次的结果夹住 Y 移位 k 次的结果。后一种情况中，附加尾部保持 Route。由 [seed_bounds](VaultSeedSound.lean)，从所有标准矩阵上的 Good3 与 Seed 可推出对所有 k 的严格上下界。
- [fixes](VaultSeedFixed.lean) 证明在 Good3 和 Twins 下，即使存在指向 q 的引用，X 在移位下也不变。
- 根据 [Fork.same](VaultSeedFork.lean)，若 M 和 P 中同一父列在 q 之前计入同一子列，则父列的下标和该子列之前的输出序列相等。

### 需要检查到哪个子列

以下假设 Matching 和所有标准矩阵上的 Good3。记 r 最后计入的子列为 d。由 [front](VaultSeedFront.lean) 得到 d 的存在性及从 d 的输出通向 q 的下标的路径。

- d 不计入子列时，由 [follow](VaultSeedFollow.lean) 和 [Front.linked](VaultSeedFront.lean)，从 d 到 q 是一系列对兄弟列的引用。无需计入中间的兄弟列。每一步从 bump 下方的高叶子前进到下一个兄弟列 j。此时由 [Link.value](VaultSeedTower.lean) 有 v(d) = W_(v(j))。在 P 一侧也读取相同的形状，[linked](VaultSeedLinked.lean) 无需限制步数即可推出 Seed。
- d 计入子列时，最后计入 [Flat](VaultSeedFlat.lean) 中的 e。e 的第 1 行父列为 r，第 2 行为 0。若 e 不计入子列，则由 [Flat.jump](VaultSeedJump.lean) 转到 e+1 的兄弟列，此后到 q 的路径与上述相同。[normalize](VaultSeedLow.lean) 比较末项下标不超过父列下标时的规范化，[terminal](VaultSeedTwo.lean) 得到 Seed。

[complete_of_deep](VaultSeedCriterion.lean) 由 Matching、Comparisons 和剩余情况下的 Seed 给出全域结论。剩余情况为 r、d、e 均计入子列的情况。例如 000 111 211 210 310 111 211 中 r = 0、d = 1、e = 3、q = 5。

### 沿计入的子列追踪到底

[constant](VaultSeedLaneRoot.lean) 处理无论沿最后计入的子列追踪多少层，第 1 行的值都与 d 相同的情况。进一步利用 [Route.no_fixed](VaultSeedNoFixed.lean) 中比较的两项之间不存在移位不动点的事实，用 [Tail.up](VaultSeedNormalize.lean) 和 [Context.resolve](VaultSeedLast.lean) 也处理了第 1 行的值在途中发生变化的情况。例如 000 111 211 210 321 420 410 111 211 中 r = 0、d = 1、q = 7，路径 0, 1, 3, 4, 6 的第 1 行为 0, 1, 1, 2, 1。末端 6 的高度与 d 相同，故可推出此情形的 Seed。

[complete_of_tips](VaultSeedHigh.lean) 的充分条件为 Matching、Comparisons、HighTips。HighTips 考察不计入子列且第 1 行高于 d 的末端 j，若其在 M 和 P 中的下标分别为 a 和 b，则问 psi_a(0) 与 psi_b(0) 之间是否存在 Route。

### 去掉对末端高度的假设

[complete_of_order 和 complete_of_comparisons](VaultSeedReduction.lean) 不假设 HighTips。前者从 Matching 和所有标准矩阵的 Good3 推出 Complete，后者从 Matching 和 Comparisons 推出 Complete。无需再对基本序列的展开展示额外的不等式。这些仍是有条件的定理。

[Context.solve](VaultSeedSolve.lean) 按计算各列输出的调用次序归纳。即使从第 1 行值较高且没有计入子列的列，也可经 [highEnd](VaultSeedEndJump.lean) 与 [highBump](VaultSeedEndBump.lean) 回到次序严格更小的输出调用。

- 用 [calc_bump](VaultSeedBumpValue.lean) 取出最后一个孙列的输出 x 后，下标为 s + w^(B + w^(C + x))。s 是第 1 行父列的下标，B 和 C 分别为外层和内层先前累加的和。
- 由 [parentFixed](VaultSeedBehind.lean) 和 [sameBumps](VaultSeedEarlier.lean) 等可知，s、B、C 在两侧相等且在移位下不变。由 [Route.cut](VaultSeedCut.lean)，两侧的和都将左侧各项保留到同一位置。由 [PairOT.powerSum](VaultSeedPowerSum.lean)，取幂后仍保留比较下一个和所需的性质。
- 由 [bumpIndex](VaultSeedBumpIndex.lean) 经过两次取幂回到原下标，再由 [from_matching](VaultSeedAll.lean) 得到不限制长度的 Seed。

### 从全域假设中去掉兄弟列的比较

由 [matching](VaultOrderMatching.lean)，若所有标准矩阵均满足 Good3，则 Matching 成立。[earlier](VaultOrderEarlier.lean) 处理展开前已有的兄弟列，[step](VaultOrderStep.lean) 处理包括副本边界处的任意兄弟列。间接情形的 [from_matching](VaultSeedAll.lean) 只需原矩阵上的 Twins。因此可按展开生成的过程归纳提供此假设。[complete_of_regular](VaultOrderMatching.lean) 的假设只有 Good3 在全域成立这一条。

### 将 Good3 分解为输出的标准性和第 2 行的根的条件

[regular_iff](VaultRegularEquiv.lean) 证明所有标准矩阵的 Good3 等价于以下两个条件的合取。

- 各列的输出为标准项。由此可推出下标的标准性。
- [Centres](VaultRegularCentre.lean) 成立。对于满足 Good3 且在第 2 行展开的矩阵 M，记末列的第 2 行父列为 r。若 n 至少为 2，则 M[n] 中 r 计入的子列的输出单调不增，且 r 的输出不超过 M 中 r 的输出。

由第 0 行的 [flat](VaultRegularFlat.lean) 和 [earlierStep](VaultRegularShort.lean) 以及第 1 行的 [pivot](VaultRegularPivot.lean) 可知，对这两行只需输出的标准性与展开前矩阵的 Good3。对第 2 行原有的各列，[old](VaultRegularOld.lean) 利用输出和下标的调用次序，同时证明子列的降序性质和值的上界。新列可由 [copy2](VaultRegularCopy.lean) 和 [copied](VaultThirdCopy.lean) 处理。综合这些结果的 [complete](VaultRegularEquiv.lean) 仍是有条件的。
