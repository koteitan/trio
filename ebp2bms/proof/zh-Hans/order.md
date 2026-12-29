[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/order.md) | [Chinese (Traditional)](../zh-Hant/order.md) | [English](../en/order.md) | [Japanese](../ja/order.md) | [Korean](../ko/order.md)

# 序的一致性

[主定理一览](../../README-zh-Hans.md#主定理)

对 $`M,N\in\mathcal M`$ 以及 $`X,Y\in\mathcal P`$ 有

```math
M\lt _{\mathrm{lex}}N\iff E(M)\lt E(N),\qquad
X\lt Y\iff F(X)\lt _{\mathrm{lex}}F(Y).
```

## 证明

### 字典序较小的矩阵可达

设 $`M\lt _{\mathrm{lex}}N`$。对从 $`N`$ 出发的展开使用良基归纳法。

- 若 $`M=\varnothing`$，则 $`N\ne\varnothing`$。用复制次数为 $`1`$ 的展开逐列删除末列，有限步即可到达 $`M`$。
- 若 $`M\ne\varnothing`$，由三元数列相对于字典序的共尾性，存在满足 $`M\leq_{\mathrm{lex}}N[n]`$ 的 $`n`$。
  - 若 $`M=N[n]`$，则一步可达。
  - 若 $`M\lt _{\mathrm{lex}}N[n]`$，则由归纳假设得 $`N[n]\to^+M`$。在路径开头加上 $`N\to N[n]`$ 即可。

这里所用的共尾性是按字典序比较列的性质，无需假设 $`E`$ 的单调性。

### 求值保持序

对所得路径 $`N\to^+M`$ 的每一步应用[下降性](complete.md)，即得 $`E(M)\lt E(N)`$。
反之，设 $`E(M)\lt E(N)`$。若 $`M=N`$ 则两值相等，若 $`N\lt _{\mathrm{lex}}M`$ 则由上述结果得 $`E(N)\lt E(M)`$。两者均矛盾，故由字典序的三歧性有 $`M\lt _{\mathrm{lex}}N`$。

特别地，若 $`E(M)=E(N)`$ 则 $`M=N`$。得出这一唯一性时未用到 $`F`$。
最后，由[搜索的正确性](graph.md)代入 $`E(F(X))=X`$ 和 $`E(F(Y))=Y`$，即得从项到矩阵的命题。

## Lean 链接

- [从字典序构造展开路径](../../../Ytosk/lean/Ytosk/V3Order.lean#L155)
- [求值的严格单调性与唯一性](../../lean/Inverse.lean#L308)
- [翻译与字典序](../../lean/Inverse/Correspondence.lean#L85)
