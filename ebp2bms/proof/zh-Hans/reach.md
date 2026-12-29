[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/reach.md) | [Chinese (Traditional)](../zh-Hant/reach.md) | [English](../en/reach.md) | [Japanese](../ja/reach.md) | [Korean](../ko/reach.md)

# 有限次展开的可达关系一致

[主定理一览](../../README-zh-Hans.md#主定理)

设 $`X,Y\in\mathcal P`$，$`M,N\in\mathcal M`$。

```math
X\to^+Y\iff F(X)\to^+F(Y),\qquad
M\to^+N\iff E(M)\to^+E(N).
```

## 证明

### 项的可达关系

若 $`X\to^+Y`$，则每次展开都使项严格减小，故 $`Y\lt X`$。
反之，设 $`Y\lt X`$，对 $`X`$ 使用良基归纳法。由基本序列的共尾性，可取满足 $`Y\leq X[n]`$ 的 $`n`$。

- 若 $`Y=X[n]`$，则 $`X\to Y`$。
- 若 $`Y\lt X[n]`$，由于 $`X[n]\lt X`$，由归纳假设得 $`X[n]\to^+Y`$。在路径开头加上 $`X\to X[n]`$。

故 $`X\to^+Y\iff Y\lt X`$。

### 矩阵的可达关系

若 $`M\to^+N`$，则由[下降性](complete.md)得 $`E(N)\lt E(M)`$。
反之，若 $`E(N)\lt E(M)`$，由[序的一致性](order.md)得 $`N\lt _{\mathrm{lex}}M`$，利用其证明中构造的路径可得 $`M\to^+N`$。

### 两种关系的比较

综上可得 $`M\to^+N\iff E(N)\lt E(M)\iff E(M)\to^+E(N)`$。
令 $`M=F(X)`$，$`N=F(Y)`$，利用[往返等式](equivalence.md)即可推出另一条结论。
此论证不要求两条路径等长。

## Lean 链接

- [矩阵的可达关系](../../lean/Inverse.lean#L514)
- [项的可达关系](../../lean/Inverse.lean#L536)
- [从项到矩阵](../../lean/Inverse/Correspondence.lean#L81)
- [从矩阵到项](../../lean/Inverse/Correspondence.lean#L97)
