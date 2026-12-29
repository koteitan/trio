[← Back](../README.md) | [Chinese (Simplified)](Weak-zh-Hans.md) | [Chinese (Traditional)](Weak-zh-Hant.md) | [English](Weak.md) | [Japanese](Weak-ja.md) | [Korean](Weak-ko.md)

# ytosk 的求值结果与 BMS 的秩一致的范围

[下一区间](Grove-zh-Hans.md) | [上一区间](Fan-zh-Hans.md) | [搜索的正确性](Locate-zh-Hans.md) | [区间证明](WeakFaceCut.lean) | [全域目标](Forest.lean)

## 已证区间

用三位数字表示一列。w 表示 omega，W_i 表示 psi_i(0)，+ 表示序数加法。

    F = 000 111 210 200
    R = 110 221 320 300
    C = F R 210
    D = F R 210 300
    t = psi_w(W_w + 1)
    v = psi_0(t + psi_1(t + W_1))
    u = psi_0(t + psi_1(t + psi_1(1)))

[Stairs.run_iff](WeakFaceCut.lean) 表明，在从 0 到 u 的整个区间内，区间逆映射返回 M 当且仅当 M 是不超过 D 的标准矩阵且按 ytosk 的 Val 表示输入项。包括两端。

- Stairs.rank_val 表明，此区间内输入项的 Term.val 与输出矩阵按 bmsAllL 2 计算的秩相等。
- Stairs.locate_iff_rank 表明，若输入项不超过 u 或候选矩阵不超过 D，则前缀搜索返回该矩阵等价于秩相等。
- 由 Stairs.steps 和 Stairs.fs_eq，对任意 k，D[k] 的值为 u[k]。

## 重复列的情形

对自然数 k, n，以下矩阵和项相对应。列右边的 ^ 表示将该列重复排列指定次数。

    M(k,n) = F R 210^k 200^n
    a(k,n) = psi_0(t + psi_1(t + W_1 * k + n))

Stairs.point_tree 给出求值及所有展开结果的证明。Stairs.point_run 表明将 a(k,n) 传给前缀搜索会得到 M(k,n)。所有 M(k,n) 均小于 D。D[k] 为 M(k,0)。

[WeakSeries](WeakSeries.lean) 利用末列为 200 时从前一个深度为 1 的位置开始的部分会重复这一事实。例如在 [Repeat.line_value](WeakSeriesCut.lean) 中，M(1,1) 的第 j 次展开是在 F 后重复排列 j 次 R 210，其值为 a(1,1)[j]。

[WeakFace](WeakFace.lean) 和 [WeakFaceRead](WeakFaceRead.lean) 给出后续列不改变开头部分读法的条件。[WeakFaceLevel](WeakFaceLevel.lean) 处理追加 200，[WeakFaceBuild](WeakFaceBuild.lean) 处理追加 210。[WeakFaceStandard](WeakFaceStandard.lean) 和 [WeakFaceOrigin](WeakFaceOrigin.lean) 证明所需的标准性。

## 中间上端点 C

[Quad.run_iff](WeakQuadCut.lean) 表明，区间逆映射返回 M，
当且仅当 M 为不超过 C 的标准矩阵且按 ytosk 的 Val 表示输入项。
上端点 C 的值为 v。包括 0 和 v。

- Quad.rank_val 表明，此区间内输入项的 Term.val 等于输出矩阵按 bmsAllL 2 计算的秩。
- Quad.locate_iff_rank 也可用于从 SRO 开始的前缀搜索。若输入项不超过 v 或候选矩阵 M 不超过 C，则在由 M 的列数决定的次数内返回 M 等价于秩相等。
- Quad.line_value 表明，对所有自然数 n，C[n+1] 的值等于 v[n]。C[0] 是空矩阵。

## 如何使展开与基本序列相对应

在 [WeakRoot](WeakRoot.lean) 和 [WeakGraft](WeakGraft.lean) 中，对单根矩阵 P，
区分根的子列贡献之和 Snoc.arg P 和规范化后 psi_0 的参数 b。
对于中间项，使用 [WeakForm](WeakForm.lean) 的 Form。
在 [WeakNormalize](WeakNormalize.lean) 中对任意项 x 证明了 Form (sf x) 和 sf (sf x) = sf x。
用 isOT 确认最终值的标准性。

1. 在 [WeakQuad](WeakQuad.lean) 中证明 P R 的第 n 次展开为 P 110 后重复排列 n 次 221 320 所得的矩阵。将各展开的值与基本序列比较，证明 P R 的值为 psi_0(b + psi_1(t)) 的条件。
2. 在 [WeakQuadTail](WeakQuadTail.lean) 中，将矩阵 D 各列的首分量加 2 后接在 P R 末尾。记 D 的值为 x，则满足条件时整体的值为 f_b(x) = psi_0(b + psi_1(t + x))。[WeakQuadBuild](WeakQuadBuild.lean) 的 Tail.build 需要追加所得矩阵的标准性、项的大小条件以及 P 与 D 的证明。
3. [WeakQuadEnd](WeakQuadEnd.lean) 表明 P R 210 的第 n 次展开的值为对 0 作用 f_b 共 n 次得到的项。构造第 n+1 次展开时，用上一步的矩阵作为步骤 2 的 D。取 P = F 时 b = t，可证明全部条件。

## 全域中的剩余问题

[Forest.Complete](Forest.lean) 是对全部可数标准项汇总逆映射存在性、满射性和秩保持性的命题。尚未在全域证明。

[WeakInsertRank](WeakInsertRank.lean) 表明，在秩为 eps(a) 的矩阵后追加 110 以及按上述方法平移后的 D，在满足定理规定的标准性和形状条件时，秩为 eps(a + w^rank(D))。eps 为 ε 数的枚举函数。
[WeakZeta](WeakZeta.lean) 迭代这一过程，给出追加 110 210 得到超过原秩的最小 eps 不动点的条件。
根据 Cap.zeta_iff，若允许假设更小矩阵的证明，则可缩小到大于 F 且秩为 eps 的不动点的极限的情形。

[WeakBlocks](WeakBlocks.lean) 和 [WeakQuadStandard](WeakQuadStandard.lean) 按矩阵形式缩小同一全域目标的范围。
Quad.bounds_iff 中剩下的是在所有更小矩阵均已证明的条件下，对满足 Blocks.Pending Quad.rule 的矩阵 M 证明以下命题。

    isOT (evaluate M) = true
    对任意 k，存在 n >= k+2 使得
    (evaluate M)[k] <= evaluate (M[n]) < evaluate M

右侧条件是 [Remaining.At](Remaining.lean)。不要求展开编号相同。


根据 [WeakHigher](WeakHigher.lean) 和 [WeakFaceCut](WeakFaceCut.lean)，可以同时使用所有 k, n 的结果。Stairs.bounds_iff 将检验上述条件的对象缩小到 Stairs.PendingAll。这表示对 R 210^k 200^n 的每一种组合都满足 Blocks.Pending。根据 Stairs.complete_above，若所有更小矩阵均已证明，只需进一步对大于 D 的矩阵证明求值结果为标准项且秩一致，就能完成全域证明。
