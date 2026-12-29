[← Back](../README.md) | [Chinese (Simplified)](Canopy-zh-Hans.md) | [Chinese (Traditional)](Canopy-zh-Hant.md) | [English](Canopy.md) | [Japanese](Canopy-ja.md) | [Korean](Canopy-ko.md)

# 将 ytosk 的逆映射推广到和

[上一区间](Arch-zh-Hans.md) | [逆映射](CanopyOrder.lean) | [定义域与实例](CanopyChecked.lean) | [秩保持性的剩余条件](CanopyReduction.lean)

记 w 为 omega，W_i = psi_i(0)，U(x) = psi_w(x)。
Lean 的入口是 `Ytosk.Inverse.Canopy.run?`。输入为 googology-lean 的 `Term`，输出为 `Option Mat`。

## 输入与输出

根据 [domain](CanopyChecked.lean)，可数标准项转换成功当且仅当满足以下条件之一。

- 在 [Arch](ArchCut.lean) 中已证明的不超过 C = psi_0(U(W_w + 2)) 的项。
- 具有以下形式的项，其中各 x_i 为标准项。

      psi_0(U(W_w + x_1) + ... + U(W_w + x_k))
      k >= 1,  C >= x_1 >= ... >= x_k > 0

对第二种形式，首先放置 000。用 Arch 转换各 x_i，给各列的第一个分量加 2，拼接在 111 210 之后。
两种方法都适用时，结果一致（[extends_old, extends_new](CanopyOrder.lean)）。

| x 的列表 | 输出 |
|---|---|
| 2 | 000 111 210 200 200 |
| 3 | 000 111 210 200 200 200 |
| 2, 1 | 000 111 210 200 200 111 210 200 |
| w | 000 111 210 200 300 |

[run_sound](CanopyOrder.lean) 表明输出是标准矩阵，按 ytosk 的 Val 求值可还原原项。
任意两个转换成功的项之间经正有限次展开可达，等价于转换后经正有限次展开可达。
[reach](CanopyOrder.lean) 是关于 trio 的定理，[bms_reach](CanopyChecked.lean) 是关于 googology-lean 的 bmsAllL 2 的定理。

## 与相同编号的基本序列项不一致的例子

    P = 000 111 210 200 200
    A = P 111 210 200
    t = U(W_w + 2)
    R = U(W_w)
    a = psi_0(t + U(W_w + 1))

这里 n 为矩阵的复制次数，ψ 的基本序列也从 0 开始编号。
当最后的 200 消失时，末尾剩下的 111 210 与内部的 111 210 的值不同。

| n | expand A n | ytosk 的求值结果 | a[n] |
|---|---|---|---|
| 0 | P | psi_0(t) | psi_0(t) |
| 1 | P 111 210 | psi_0(t + U(W_1)) | psi_0(t + R) |
| 2 | P 111 210 111 210 | psi_0(t + R + U(W_1)) | psi_0(t + R + R) |

根据 [branch_between](CanopyStep.lean)，在本例中对任意 n >= 1 有

    a[n-1] < evaluate (expand A n) < a[n]

[interleave](CanopySup.lean) 表明，对所有转换成功的非空矩阵，两侧展开结果的值互相共尾。
这里 bmsAllL 2 的第 i 项对应于复制次数 i+1。
由 [value_sup](CanopySup.lean)，输入项的序数等于对这些矩阵求值得到的各序数分别加 1 后的上确界。

## 转换基本序列项本身会怎样

改变上例末尾的 1 时，不论前置部分多长，以下结论均成立。

- 末尾为 1 且复制次数 n >= 1 时，有上述严格不等式（[last_one](CanopyExact.lean)）。
- 末尾为 y+1 且 y > 0 时，对所有 n >= 0，转换 a[n] 得到的矩阵与 expand A n 相同（[successor_commutes](CanopyExact.lean)）。
- 末尾大于 1 时，包括极限数在内，所有正编号的基本序列项和矩阵展开结果都属于转换所给出的对应（[images](CanopyBridge.lean)）。

最后一种情形中，将基本序列项 a[n] 的转换结果记为 B(n)。
根据 [sandwich](CanopyBridge.lean)，对任意 k >= 0，存在 k < i < j 使得以下可达关系成立。每个箭头都表示在 trio 中展开正有限次。

    B(j+1)  -->  expand A i  -->  B(k+1)

这里比较的是矩阵本身的可达关系，未使用秩保持性假设。

## 秩保持性的剩余问题

上述上确界使用的是按 ytosk 读取展开所得矩阵的值。
对直至 C 的整个区间，已证明它与矩阵自身的秩相同，而对大于 C 的部分，尚无一般证明。

[rank_iff](CanopyReduction.lean) 表明，不超过 000 111 210 210 的所有标准矩阵的秩保持性等价于以下条件 Tails。

- 在大于 000 111 210 200 200 且小于 000 111 210 210 的标准矩阵中，考虑在 `trunk S` 后拼接 111 210 至少一次所得的矩阵。
- S 满足 `Good S`。即每个块的内容非空且有展开树的证明，整体对应的项也是标准项。
- 对每个这种形式的矩阵，还需证明由它出发的整棵展开树满足 `Certified`。仅对末尾的 111 210 求值还不够。

直至该上端点的整个区间与本次 `run?` 能处理的输入集合不同。
