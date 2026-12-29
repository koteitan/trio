[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/cofinal.md) | [Chinese (Traditional)](../zh-Hant/cofinal.md) | [English](../en/cofinal.md) | [Japanese](../ja/cofinal.md) | [Korean](../ko/cofinal.md)

# 双向共尾性

[主定理一览](../../README-zh-Hans.md#主定理)

设 $`X,Y\in\mathcal P`$，$`M,N\in\mathcal M`$。下列两条成立。

- 若 $`F(X)\to N`$，则存在 $`Y`$ 使得 $`X\to Y`$ 且 $`F(Y)\to^*N`$。
- 若 $`E(M)\to Y`$，则存在 $`N`$ 使得 $`M\to N`$ 且 $`E(N)\to^*Y`$。

换言之，对于先翻译再走一步所到达的点，也可以在原系统中先走一步再翻译，然后再走有限步到达该点。

## 证明

### 从项到矩阵

设 $`F(X)\to N`$。令 $`Z=E(N)`$。由[双射](equivalence.md)和[下降性](complete.md)可得

```math
F(Z)=N,\qquad Z\lt E(F(X))=X.
```

由基本序列的共尾性，为使 $`Z\leq X[n]`$ 成立可选取相应的 $`n`$。令 $`Y=X[n]`$，则 $`X\to Y`$。

- 若 $`Z=Y`$，则 $`F(Y)=N`$，零步即可到达。
- 若 $`Z\lt Y`$，则由[可达关系的一致性](reach.md)得 $`F(Y)\to^+F(Z)=N`$。

### 从矩阵到项

设 $`E(M)\to Y`$。由[可达关系的一致性](reach.md)及 $`F(E(M))=M`$ 得 $`M\to^+F(Y)`$。
路径长度为正，故可分离出第一步。

```math
M\to N\to^*F(Y).
```

- 若 $`N=F(Y)`$，则 $`E(N)=Y`$。
- 若 $`N\to^+F(Y)`$，再用可达关系的一致性得 $`E(N)\to^+E(F(Y))=Y`$。

两种情形下都有 $`E(N)\to^*Y`$。

## Lean 链接

- [从项的基本序列选取展开结果的引理](../../lean/Inverse.lean#L562)
- [双向共尾性](../../lean/Inverse/Correspondence.lean#L101)
