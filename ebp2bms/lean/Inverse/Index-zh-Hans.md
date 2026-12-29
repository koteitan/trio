[← Back](../README.md) | [Chinese (Simplified)](Index-zh-Hans.md) | [Chinese (Traditional)](Index-zh-Hant.md) | [English](Index.md) | [Japanese](Index-ja.md) | [Korean](Index-ko.md)

# 将 googology-lean 的转换推广到基本序列的各项

[下标 omega+1 的区间划分](OmegaPartition-zh-Hans.md) | [所有展开结果的上界](Shield-zh-Hans.md) | [在 A(w+1) 以下再走一步](OmegaBundle-zh-Hans.md) | [秩的证明](../../../rank.md) | [前缀搜索](Locate-zh-Hans.md) | [已知秩的区间](Fan-zh-Hans.md)

记 `W_b = psi_b(0)`、`A(b) = psi_0(W_b)`。设下标 b 为非负且小于 epsilon_0 的标准项。

[原映射](https://github.com/koteitan/googology-lean/blob/main/Googology/Goals/TrioReach.lean)以 A(b) 为输入。对于后继下标，基本序列中途就会超出定义域。因此限制在原定义域内的共尾性存在反例。

[IndexExtension.lean](IndexExtension.lean) 的 `Ytosk.Inverse.Index.Extension.convert?` 转换 A(b) 及其全部基本序列项。将其记为 f。输入为 googology-lean 的 Term，输出为 Option Mat。超出范围时返回 none。该范围已由 domain_iff 和 convert_iff 证明。

| 输入 | f 的输出 |
|---|---|
| 自然数 n | n 个 (000) |
| A(0) = omega | (000)(100) |
| A(b), b > 0 | 与原 exbToTrio 相同的矩阵 |
| A(b+1) 的第 n 个基本序列项 | towerMatrix b n |

仅对 A(0) 修正了原输出。原输出为空矩阵，值为 0，故不对应 omega。[val_iff](IndexGoals.lean) 和 [run_iff](IndexTrace.lean) 确定了原输出正确的条件为 b > 0。

## 已证明哪些性质

- 根据 [convert_val](IndexExtension.lean)，转换成功时矩阵为标准形，且 ytosk 的 Val 等于输入。
- 由 [reach 和 compare_rank](IndexOrder.lean)，任意两个可转换的项之间经正有限次展开的可达性与秩的大小关系都双向对应。
- 由 [input 和 cofinal_at](IndexCofinal.lean)，对所有 A(b)，以下两个条件成立。

```text
若 A(b) -> c，则 f(A(b)) ->+ f(c)
若 f(A(b)) -> M，则存在 c 使 A(b) -> c 且 f(c) ->* M
```

箭头使用 googology-lean 的 exbOT 和 bmsAllL 2 的展开。+ 表示一次以上，* 表示零次以上。由这两个条件，rank_at 证明了秩保持性的一个归纳步骤。未使用全域的 Desc3 或 EvalCof。

## 后继下标的情形

令 `T(b,n) = psi_0(psi_b^(n+1)(0))`。这是 A(b+1) 的基本序列的第 n 项。
在矩阵侧，将 f(A(b+1)) 的第 n 次展开记为 D(n)。这里 n 从 0 起算，在 ytosk 中复制次数为 n+1。

| b | 矩阵的序 |
|---|---|
| 0 | f(T(0,n)) = D(n+1) |
| 后继 | f(T(b,n)) = D(n) |
| 正极限 | f(T(b,n)) < D(n) < f(T(b,n+1)) |

在正极限的情形下，D(n) 末尾有横向延伸的列。在其后再次放置 A(b) 的最后一个加法单元去掉首列的部分，即得到 f(T(b,n+1))。[IndexReplay.lean](IndexReplay.lean) 表明可用 BM4 展开实现此复制。

例如，当 b = omega 时，顺序如下。

```text
f(T(b,0))   (000)(111)
D(0)        (000)(111)(210)
f(T(b,1))   (000)(111)(210)(111)
D(1)        (000)(111)(210)(310)
```

[IndexPair.lean](IndexPair.lean) 表明复制的标记列决定末端的下标，不会重复计入父列的和。[tower_val](IndexTwin.lean) 对所有 b 和 n 证明读回的正确性。根据 [tower_cofinal](IndexTower.lean)，对任意 D(k)，可取任意大的 n 使得从 f(T(b,n)) 可到达 D(k)。

[interleave 和 value_eq](IndexLocal.lean) 表明，对所有正下标，原矩阵的展开结果的 ytosk 值与基本序列互相共尾，输入的秩等于“各展开结果的值加 1 后的上确界”。展开所得矩阵的秩与 ytosk 值一致尚需另证。

## 秩一致的范围

[IndexRank.lean](IndexRank.lean) 的 below 对所有可转换且不超过 T(omega,1) 的项证明了秩相等以及前缀搜索成功。特别地，这包括所有有限下标的塔。

根据 reduction，f 的整个定义域上的秩保持性恰归结为以下两组的秩保持性。

- T(omega,n) 其中 n >= 2
- T(b,n) 其中 omega < b < epsilon_0 且 n >= 1

n = 0 时为 A(b) 本身。原正下标的秩由 googology-lean 的 trioSource_rank_reduction 归结到大于 omega 的后继下标。此处使用 [tower_rank](IndexTower.lean)。若任意高的塔都有秩相等，则其上确界 A(b+1) 的秩也相等。

上述两组的证明，以及对任意可数标准项的[前缀搜索](Locate-zh-Hans.md)的全域证明尚未完成。

## 下标为 omega 的塔的基本序列

[omega_segment](OmegaDomain.lean) 证明，对 f 的定义域内所有不超过 A(omega+1) 的输入，前缀搜索与 f 返回同一矩阵。进一步，对每个输入，基本序列的各项以及矩阵的各展开结果的搜索均成功。这就是 [Closed](LocateClosed.lean)，它包含上述可达性和共尾性两个条件。

详细考察 T(omega,n+1) 的例子。设 U(x) = psi_omega(x)，则基本序列的第 k 项为 psi_0(U^(n+1)(W_k))。矩阵侧的展开如下所示，编号相差 1。

| 对 T(omega,2) 的操作 | 矩阵 | 对应的基本序列项 |
|---|---|---|
| 展开前 | (000)(111)(210)(310)(111) | |
| 前缀搜索得到的第 0 项的像 | (000)(111)(210)(300) | 0 |
| bmsAllL 2 的第 0 次展开 | (000)(111)(210)(310) | 1 |
| bmsAllL 2 的第 1 次展开 | (000)(111)(210)(310)(110)(221)(320)(420) | 2 |

- [expand_top](OmegaTower.lean) 表明复制含有 n+1 个横向列的块时，第一行和第二行的值逐次增加 1。
- 根据 [eval_step](OmegaRead.lean) 和 [match_step](OmegaSteps.lean)，制作 k+1 个副本时，最后一个副本的下标为 k+1，整体的值等于第 k+1 个基本序列项。[no_match](OmegaSteps.lean) 表明它与第 k 个基本序列项不等。
- [first_hit](OmegaHit.lean) 表明，将单个副本的末列 (n+2,1,0) 改为 (n+2,0,0) 就得到第 0 项。这样，对所有自然数 k，[child](OmegaClosed.lean) 都给出基本序列项的矩阵。
- [bound](OmegaPrefix.lean) 表明复制过程中所有前缀的值都小于完成后的值。利用这一点，[positive 和 closed](OmegaClosed.lean) 保证了剩余搜索的成功。

根据 [rank_at](OmegaSteps.lean)，固定 n 时，若对任意大的复制次数矩阵的秩与值相同，则在 T(omega,n+1) 处秩相等。再若这样的 n 可任意大，由 successor_rank 推出 A(omega+1) 的秩也相等。这里假设的复制后矩阵的秩尚未证明。

## 再展开一次时

记 T(omega,n+2) 的第 k+1 个基本序列项为 S。n 和 k 是任意自然数。记 S 的第 j 个基本序列项的像为 C(j)，S 的像在 bmsAllL 2 中的第 j 次展开为 D(j)。

在 [second 和 middle](OmegaWindow.lean) 中证明了以下结论。

- C(0) 等于 T(omega,n+2) 的第 k 个基本序列项的像。
- C(j+1) 是在 D(j+1) 末尾只追加一列所得的矩阵，且为 D(j+2) 的真前缀。
- 因此 D(j+1) < C(j+1) < D(j+2)。这里从较大的矩阵经有限次展开可以到达较小的矩阵。

例如，若 n = k = 0，则 S 的像为 (000)(111)(210)(310)。

| 矩阵 | 列的排列 |
|---|---|
| D(0) | (000)(111)(210) |
| D(1) | (000)(111)(210)(300)(411)(510) |
| C(1) | (000)(111)(210)(300)(411)(510)(600) |
| D(2) | (000)(111)(210)(300)(411)(510)(600)(711)(810) |

在 [between](OmegaActual.lean) 中证明了 D(j+1) 的值介于 S 的第 j 项与第 j+1 项之间。[trail_bound](OmegaTrail.lean) 表明 D(j) 的所有真前缀的值都小于 D(j) 的值。由 [second_hit 和 sub_closed](OmegaSeek.lean)，对所有 C(j) 和 D(j) 前缀搜索均成功。对于 D(j)，这是以该矩阵的 ytosk 值为输入时的结果。

由 [rank_of_cofinal](LocateRank.lean) 和 [sub_rank](OmegaRank.lean)，若对任意大的 j，C(j+1) 与 D(j+1) 至少一者的秩等于其值，则在 S 处也相等。可根据 j 选择使用哪一方。第二层秩的证明尚需验证此条件。

## 扩展定义域上共尾性的局限

[search 和 convert_run](IndexSearch.lean) 表明，在 b < epsilon_0 的全域内，若 f 返回矩阵 M，则前缀搜索也会在与列数相应的预算下返回 M。此外，由 source_closed，A(b) 的基本序列项和 f(A(b)) 的展开结果全部可由前缀搜索处理。

另一方面，若从 f 的定义域中选取共尾性的见证，则由 [cofinal_iff 和 step_closed_iff](IndexGapDomain.lean)，以下三个条件等价。

1. 输入是自然数或 A(b)。
2. 输入的所有基本序列项都在 f 的定义域内。
3. 限制在 f 的定义域上的共尾性在该输入处成立。

定义域中小于 T(b,n+1) 的项有最大元 T(b,n)。但 f(T(b,n+1)) 一次展开即可到达大于 f(T(b,n)) 的矩阵。定义域中没有能到达这一矩阵的见证。escapes 表明存在超出定义域的基本序列项，misses 表明存在不在像中的展开结果。例如在上面考察的 T(omega,2) 中，这样的项和矩阵都可由前缀搜索处理。

在 [checked](IndexChecked.lean) 中以 googology-lean 的 TransGoals 形式汇总了结果。单射性已证明。单步保持性、可交换性、满射性、仅限定义域内的全点共尾性都存在反例。秩相等尚未解决，rank_goal_iff 表明它归结为上述两组。

## 后继下标的塔的基本序列

[SuccReach.lean](SuccReach.lean) 的 child 对所有 b < epsilon_0 和自然数 n, j，返回 T(b+1,n+1) 的第 j 个基本序列项的原像 C(j)。记 D(j) 为 T(b+1,n+1) 的像在 bmsAllL 2 中的第 j 次展开。复制次数为 j+1。

    D(j) < C(j) < D(j+1)

child_val 证明与 ytosk 的 Val 一致，child_between 证明上式两侧的有限次可达性。因此可下降到基本序列项的像（child_step）。此外，对每个展开结果 D(j)，可从同一 j 的 C(j) 下降到 D(j)（child_cofinal）。这里的共尾性进一步扩大了此前 f 的定义域。

### 构造方法

[首次展开](SuccContext.lean) D(0) 是 T(b+1,n) 的像。记从 D(j+1) 开头取比 D(j) 的长度多一列的部分为 H(j)。

- 若 b 是 0 或后继序数，则 C(j) = H(j)。由 [simple_hit](SuccTip.lean)，用前缀搜索也能得到它。
- 若 b 为正极限序数，则 H(j) 的值严格小于目标。[tip_iff](SuccExact.lean) 精确给出了只加一列的方法成立的条件。C(j) 是在 H(j) 末尾再追加一次 b 的最后一个标记所得的矩阵。[tagged_roots](SuccLimit.lean) 和 [tagged_standard](SuccReach.lean) 保证了这一构造及其标准性。此情形下前缀搜索能否重现 C(j) 尚未证明。

例如，若 n = 0, j = 0，则有以下结果。

| b | D(0) | C(0) | D(1) |
|---|---|---|---|
| 0 | (000)(110) | (000)(110)(200) | (000)(110)(200)(310) |
| omega | (000)(111)(210)(320) | (000)(111)(210)(320)(410)(111) | (000)(111)(210)(320)(410)(520) |

[raw_between](SuccActual.lean) 直接比较矩阵的值和 googology-lean 的基本序列。根据 no_match，对任意 i 和 j，D(i) 的值都不等于第 j 个基本序列项。所有 D(j) 和 H(j) 均可通过以各自的值为输入的前缀搜索得到（[copy_hit 和 tip_hit](SuccInterval.lean)）。

### 归结到秩

[value_eq](SuccRank.lean) 证明了以下命题。

    P(T(b+1,n+1)) = sup_j (value(D(j)) + 1)
    B(f(T(b+1,n+1))) = sup_j (B(D(j)) + 1)

这里 value 表示将 ytosk 读取的项解释为序数的结果。rank_iff 表明左右两侧秩相等与右侧两个序列互相共尾等价。根据 [rank_two](SuccInterval.lean)，若对任意大的 n 都有任意大的 j 使得 D(j) 和 H(j) 之一的秩与值相同，则推出原转换在 A(b+2) 处的秩保持性。

## 沿基本序列再走一步

将 [NextConvert.lean](NextConvert.lean) 的 `Ytosk.Inverse.Index.NextLayer.convert?` 记为 g。
输入为项本身。无需指定它出现在何项的基本序列中，也无需指定是第几项。

- 对 f 成功的输入，返回同一矩阵（extends_first）。
- 对 f 的定义域中除 0 外的任意 a，可转换 a 的全部基本序列项，包括第 0 项（step）。
- 由 [Graph.val 和 Graph.reach](NextGraph.lean)，在 g 的整个定义域上 ytosk 的 Val 与输入相等，并保持及反映有限次展开的可达性。Graph.compare_rank 也给出了秩大小关系的对应。
- 对 f 的定义域内的所有 a，对 f(a) 的任一展开结果，都有可下降到该结果的 g(b)。b 可取为 a 的基本序列项（cofinal_at）。此处见证 b 所用的定义域为 g 的定义域。

以下令 a = T(b,n+1)，记 a 的第 i 个基本序列项为 c(i)，f(a) 在 bmsAllL 2 的第 j 次展开为 D(j)。D(j) 的复制次数为 j+1。

| b | g 的转换方法 |
|---|---|
| 0 | 在已有的已证区间内转换小于 A(1) 的所有项 |
| 后继 | [SuccDecode](SuccDecode.lean) 还原下标、塔高和基本序列编号。对所有 i 有 D(i) < g(c(i)) < D(i+1) |
| 最后一个加法单元为 omega^t 且 t 为正极限 | [BandStep](BandStep.lean) 和 [BandZero](BandZero.lean) 证明了所有 i 的前缀搜索成功 |
| 最后一个加法单元为 omega^(t+1) | 根据 [LinkSteps](LinkSteps.lean)，g(c(j+1)) = D(j)。[LinkFirst](LinkFirst.lean) 计算第 0 项，证明 f(T(b,n)) < g(c(0)) < D(0) |

极限下标的判定见 [BandCases](BandCases.lean)。
[NextDecode](NextDecode.lean) 的 number 追踪 b 的最后一个指数，还原基本序列编号。
[NextConvert](NextConvert.lean) 的 convert_iff 用 [NextGraph](NextGraph.lean) 的 Graph 刻画成功的输入与输出。
根据 [both](NextCofinal.lean)，可取不小于两侧任意展开结果的对应对。

### 最后一个指数为后继时的第 0 项

当 b = a + omega^(t+1) 时，b 的第 0 个基本序列项为 a。
[LinkFirst.matrixAt](LinkFirst.lean) 将 b 的矩阵之后的 n+1 列中最后一列的第二个分量减 1。
若 a 为正，则在其后再追加一次 a 的最后一个加法单元的标记。
以下是 n = 0 的例子。

| b | g(c(0)) |
|---|---|
| omega | (000)(111)(200) |
| omega + omega | (000)(111)(210)(321)(410)(111) |

### 限制在 g 的定义域上的共尾性

根据 [accepted_iff](NextDomain.lean)，g 的定义域为小于 A(1) 的所有项与从原 A(b) 沿基本序列走零步、一步或两步得到的所有项的并集。
[cofinal_iff 和 step_closed_iff](NextBoundary.lean) 表明，对于可用 g 转换的 x，以下三条等价。

- x 属于 f 的定义域，或小于 A(1)。
- x 的所有基本序列项都可用 g 转换。
- 对 g(x) 的任意展开结果，均有可下降到该结果的 g(y)。y 为 x 的基本序列项。

对其他所有点 x，[Point.prev](NextGap.lean) 给出 g 的定义域内紧邻 x 之前的项。
根据 [Point.live](NextLive.lean)，g(x) 的末列不是 (000)，故可取一个严格超过该紧前项的像的展开结果。
该展开结果不属于 g 的像。这是限制在 g 的定义域内时的反例。

### 利用展开结果计算秩

[IndexDescent](IndexDescent.lean) 在 f 的整个定义域上，对包括复制次数 0 在内的所有展开，证明值的标准性、相对于父矩阵的严格下降及关于复制次数的非严格单调性。对非空输出，展开矩阵后读出的值的序列与输入的基本序列互相共尾。

[IndexSup](IndexSup.lean) 将上述两个上确界公式推广到所有非空 f(a)。
[NextRank](NextRank.lean) 的 rank_of_children 从可用 g 转换的 a 的基本序列项的秩保持性推出 a 的秩保持性。
rank_of_points 假设在 f 的定义域之外本次新增的 Point 保持秩。由 [NextChecked](NextChecked.lean) 的 rank_goal_iff，g 全域的秩保持性等价于在超过 [Fan 区间](Fan-zh-Hans.md)的 Point 上保持秩。此处尚未证明。
同一文件中的 checked 以 googology-lean 的 TransGoals 形式汇总了单射性的证明以及单步保持性、可交换性、满射性、定义域内全点共尾性的反例。
