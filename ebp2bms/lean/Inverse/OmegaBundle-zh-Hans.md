[← Back](../README.md) | [Chinese (Simplified)](OmegaBundle-zh-Hans.md) | [Chinese (Traditional)](OmegaBundle-zh-Hant.md) | [English](OmegaBundle.md) | [Japanese](OmegaBundle-ja.md) | [Korean](OmegaBundle-ko.md)

# 在 A(w+1) 以下沿基本序列再走一步

[原映射及至多两步的转换](Index-zh-Hans.md) | [已证区间](Grove-zh-Hans.md) | [转换函数](OmegaBundleConvert.lean) | [原映射的秩的剩余条件](OmegaBundleSup.lean)

设 w 为 omega，W = psi_w(0)，W_i = psi_i(0)，U(x) = psi_w(x)。
令 A(b) = psi_0(W_b)。T(b,n) 为 A(b+1) 的基本序列的第 n 项，
T(w,n) = psi_0(U^(n+1)(0))。U 的上标表示迭代次数。
方括号表示 googology-lean 从第 0 项开始的基本序列。

## 使用方法

```lean
import Inverse.OmegaBundleChecked
open Googology.Notation.ExBuchholz
open Ytosk.Inverse.Index.NextLayer.Deeper

#eval convert? (Input.term ⟨0,0,2⟩).1
-- some [(0,0,0),(1,1,1),(2,1,0),(2,1,0),(1,1,1)]
#eval convert? Term.tw
-- some [(0,0,0),(1,0,0)]
#eval convert? Term.tW
-- none
```

输入为 Term。Input.term ⟨n,i,j⟩ 用来构造示例 T(w,n+2)[i][j]。
[decode](OmegaBundleDecode.lean) 从项还原 U 的迭代次数、下标及基本序列的编号。
用还原的数重建输入，仅当它与原项相等时才采用。

根据 [accepted_iff](OmegaBundleConvert.lean)，可转换的恰好是满足以下任一条件的可数标准项。
记原转换为 g，本次转换为 h。

- 能用 g 转换。
- 不超过 [Grove 的上端点 c](Grove-zh-Hans.md)。
- 是某个可用 g 转换且不超过 A(w+1) 的项的基本序列项。

extends_old 表明 g 的全部输出均得到保留。
[original_goal](OmegaBundleChecked.lean) 表明在正下标时与原来的 exbToTrio 一致。
对 A(0) 使用原有的修正。
Pair.val 给出与 ytosk 的 Val 的一致性，Pair.reach 给出一次或多次展开的可达性的保持与反映，
Pair.compare_rank 给出秩的大小关系的一致性。

## 共尾性成立的范围

根据 [cofinal_iff](OmegaBundleChecked.lean) 和 [Pair.closed_iff](OmegaBundleCofinal.lean)，
对可用 h 转换的项 a，以下三条等价。

1. a 属于[至多一步的转换 f](Index-zh-Hans.md) 的定义域，或不超过 c，或能用 g 转换且不超过 A(w+1)。
2. a 的所有基本序列项都能用 h 转换。
3. 对 h(a) 的每个展开结果 M，存在 a 的基本序列项 b，使得从 h(b) 经零次或多次展开可到达 M。

特别地，对 T(w,n+2)[i][j]，这一条件成立当且仅当 i = 0 时 j 为 0 或 1，i > 0 时 j = 0（fresh_iff）。
T(w,2)[0][2] 能用 h 转换，但条件 3 不成立。[Pair.missing](OmegaBundleCofinal.lean) 还表明在该点存在不属于 h 的像的展开结果。

## 如何处理第 0 个基本序列项

在 [GroveIndex](GroveIndex.lean) 中证明了 g 的输出中没有介于以下两个矩阵之间的矩阵。
较小者是 T(w,1) 的像，较大者是 T(w,2)[0] 的像。

    000 111 210 111
    000 111 210 300

记在 000 111 之后从深度 2 到 n+1 依次排列 (d,1,0) 所得的矩阵为 B(n)。B(0) 为 000 111。
H(n) 是在 B(n) 后追加 (n+2,1,0) 和 (n+3,0,0) 所得的矩阵，是 T(w,n+2)[0] 的像。
D(n,k) 是 H(n) 的第 k 次展开，在 BM4 中使用复制次数 k+1。
令 I(n,k) = h(T(w,n+2)[0][k])。

| 矩阵 | B(n) 之后的列 | 作用 U 共 n+1 次再用 psi_0 包裹之前的参数 |
|---|---|---|
| D(n,k) | k+1 个 (n+2,1,0) | W*k + W_1 |
| I(n,k+1) | k+1 个 (n+2,1,0) 和 111 | W*(k+1) |

I(n,0) 为 T(w,n) 的像。
在 [OmegaBundleSteps](OmegaBundleSteps.lean) 中证明了两侧的展开公式，
在 [OmegaBundleSearch](OmegaBundleSearch.lean) 中证明了以下严格顺序。

    I(n,k) < D(n,k) < I(n,k+1)

这里 < 表示从右侧矩阵经一次或多次展开可到达左侧矩阵。
[Joined.closed](OmegaBundleClosed.lean) 结合这一结果和正编号的结果，证明对不超过 A(w+1) 的所有 g 的输入，两侧的任意展开结果都能使前缀搜索成功。

## 秩一致性的剩余条件

[OmegaBundleRank](OmegaBundleRank.lean) 的 rank_iff 表明，h 整个定义域上的秩保持性等价于以下两组上的秩保持性。

- 对 b > w 的 T(b,n+1)[i] 的像。
- T(w,n+2)[i][j] 的像中，i = 0 时满足 j >= 2，i > 0 时满足 j >= 1 的部分。

[OmegaBundleSup](OmegaBundleSup.lean) 的 original_iff 给出了原 exbToTrio 在所有正下标处保持秩的另一个充要条件。
对每个 b，取以下项序列 u 及对应的矩阵序列 f。

| b | u(n) | f(n) |
|---|---|---|
| w | psi_0(U^(n+1)(W*2)) | B(n) 后接 2 个 (n+2,1,0) 和 111 |
| 大于 w 且小于 epsilon_0 | T(b,n+1)[0] | g(u(n)) |

记 u(n) 的秩为 P(n)，f(n) 的秩为 Q(n)，则充要条件是以下两式对所有 b 均成立。

    对所有 i，存在 j 使得 Q(i) <= P(j)
    对所有 i，存在 j 使得 P(i) <= Q(j)

这是因为 A(b+1) 的秩为 sup_n (P(n)+1)，其像的秩为 sup_n (Q(n)+1)。
无需假设每个 n 都满足 P(n) = Q(n)。对所有 b 证明这两个不等式的问题尚未解决。
