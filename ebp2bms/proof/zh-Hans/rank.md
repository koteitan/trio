[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/rank.md) | [Chinese (Traditional)](../zh-Hant/rank.md) | [English](../en/rank.md) | [Japanese](../ja/rank.md) | [Korean](../ko/rank.md)

# 展开的秩与序数值的一致性

[主定理一览](../../README-zh-Hans.md#主定理)

对 $`X\in\mathcal P`$、$`M\in\mathcal M`$ 有

```math
\mathrm{rk}_{\mathcal M}(F(X))
=\mathrm{rk}_{\mathcal P}(X)
=\lVert X\rVert,\qquad
\mathrm{rk}_{\mathcal M}(M)=\lVert E(M)\rVert.
```

## 证明

对良基的展开关系，利用展开结果的秩递归定义其秩。为简化记号，以下将两种秩都记为 $`r`$。

- 若 $`A`$ 已停止，则 $`r(A)=0`$。
- 否则，$`r(A)=\sup\{r(B)+1\mid A\to B\}`$。

因此，若 $`A\to^+B`$ 则 $`r(B)\lt r(A)`$，若 $`A\to^*B`$ 则 $`r(B)\leq r(A)`$。

对从 $`X`$ 出发的展开使用良基归纳法证明 $`r(F(X))=r(X)`$。
对所有 $`X\to Y`$ 假设 $`r(F(Y))=r(Y)`$。

### 矩阵的秩不超过项的秩

任取 $`F(X)\to N`$。由[共尾性](cofinal.md)，存在满足 $`X\to Y`$ 且 $`F(Y)\to^*N`$ 的 $`Y`$。因此，

```math
r(N)+1\leq r(F(Y))+1=r(Y)+1\leq r(X).
```

对所有 $`N`$ 取上确界即得 $`r(F(X))\leq r(X)`$。

### 项的秩不超过矩阵的秩

任取 $`X\to Y`$。由[可达关系的一致性](reach.md)可得 $`F(X)\to^+F(Y)`$。因此，

```math
r(Y)+1=r(F(Y))+1\leq r(F(X)).
```

对所有 $`Y`$ 取上确界即得 $`r(X)\leq r(F(X))`$。由两个不等式知两种秩相等。

### 与项所表示的序数一致

使用可数标准项构造的两条已知性质。标准项的序与序数值的大小关系一致，若 $`\alpha\lt \lVert X\rVert`$，则存在满足 $`\lVert Y\rVert=\alpha`$ 的标准项 $`Y\lt X`$。

对从 $`X`$ 出发的展开使用良基归纳法证明 $`r(X)=\lVert X\rVert`$。

- 若 $`X=0`$，则两边都是 $`0`$。
- 设 $`X\ne 0`$。
  - 对所有 $`n`$ 都有 $`r(X[n])=\lVert X[n]\rVert\lt \lVert X\rVert`$。对后继序数取上确界得 $`r(X)\leq\lVert X\rVert`$。
  - 对任意 $`\alpha\lt \lVert X\rVert`$，根据上述性质取 $`Y\lt X`$。由基本序列的共尾性知存在满足 $`Y\leq X[n]`$ 的 $`n`$。因此 $`\alpha=\lVert Y\rVert\leq\lVert X[n]\rVert=r(X[n])\lt r(X)`$。这对所有 $`\alpha\lt \lVert X\rVert`$ 都成立，故 $`\lVert X\rVert\leq r(X)`$。

最后代入 $`X=E(M)`$ 并使用 $`F(E(M))=M`$。

## Lean 链接

- [矩阵展开约定的差异与秩](../../lean/Inverse.lean#L232)
- [用两个不等式证明秩保持不变](../../lean/Inverse.lean#L579)
- [秩与序数值的一致性](../../lean/Inverse/Correspondence.lean#L115)
- [可数标准项的秩与序数值](https://github.com/koteitan/googology-lean/blob/main/Googology/Notation/ExBuchholz/RankVal.lean#L26)
