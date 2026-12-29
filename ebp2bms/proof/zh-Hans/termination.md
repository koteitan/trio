[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/termination.md) | [Chinese (Traditional)](../zh-Hant/termination.md) | [English](../en/termination.md) | [Japanese](../ja/termination.md) | [Korean](../ko/termination.md)

# 标准三元数列的终止性

[主定理一览](../../README-zh-Hans.md#主定理)

设 $`M_0\in\mathcal S`$。每一步任取自然数 $`n_i`$，令 $`M_{i+1}=M_i[n_i]`$，出现空矩阵时停止。
无论如何选取 $`n_i`$，都将在有限步内停止。

## 证明

先验证展开结果不会回到端点 $`S`$。

- 若 $`M=S`$，则 $`S[n]`$ 的列数为 $`1+3n`$。而 $`S`$ 有 $`5`$ 列，不存在满足 $`1+3n=5`$ 的自然数 $`n`$。
- 若 $`M\in\mathcal M`$ 且 $`M\ne\varnothing`$，则由[下降性](complete.md)知 $`M[n]`$ 有求值结果。由于[端点无求值结果](image.md)，故 $`M[n]\ne S`$。

假设可无限展开。即使在 $`M_0=S`$ 的情形下，从 $`M_1`$ 起的所有矩阵也都属于 $`\mathcal M`$，且均非空。因此，

```math
E(M_1)\gt E(M_2)\gt E(M_3)\gt \cdots
```

构成可数标准项的无穷严格下降序列。这与标准项的序的良基性矛盾，故展开必在有限步内停止。
非空矩阵必可展开，故停止时的矩阵为 $`\varnothing`$。

### 本论证所用的前提

在推导[求值的下降性](complete.md)时，归纳法使用了已知的三行矩阵展开的良基性。
因此，这里证明的是从下降性推出终止性的蕴涵以及它在标准矩阵上的应用。
不预先使用矩阵的良基性而构造性地推出终止性，这一[最初的课题](../../../README-zh-Hans.md#终止性的构造性证明)仍未解决。

## Lean 链接

- [引入矩阵的良基性](../../lean/Inverse.lean#L211)
- [标准项的良基性](../../../Ytosk/lean/Ytosk/WF.lean#L272)
- [求值的下降性](../../lean/Inverse/Correspondence.lean#L17)
- [归结为含端点的终止性](../../../Ytosk/lean/Ytosk/V3Top.lean#L611)
