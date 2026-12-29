[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/not_one_step.md) | [Chinese (Traditional)](../zh-Hant/not_one_step.md) | [English](../en/not_one_step.md) | [Japanese](../ja/not_one_step.md) | [Korean](../ko/not_one_step.md)

# 单步保持性及与展开可交换性的反例

[主定理一览](../../README-zh-Hans.md#主定理)

对 $`F`$ 和 $`E`$ 而言，一步展开都不一定映为一步展开。
因此，也无法通过统一更换展开下标使翻译与展开可交换。

## 证明

使用以下两对对象。

```math
\begin{aligned}
X&=\psi_0(\Omega_\omega), & M&=F(X)=(0,0,0)(1,1,1),\cr
Y&=\omega, & N&=F(Y)=(0,0,0)(1,0,0).
\end{aligned}
```

### 从项到矩阵

由于 $`\mathrm{dom}(\omega)=\omega`$，$`\omega[0]=0`$，可得 $`\Omega_\omega[0]=\psi_0(0)=1`$。
因此 $`X[0]=\psi_0(1)=\omega=Y`$。

另一方面，对于 $`M`$ 的末列有 $`t=2`$，$`p=0`$，故 $`M[n]`$ 是将 $`(j,j,0)`$ 按 $`j=0,\ldots,n-1`$ 的顺序排列所得的矩阵。

- 若 $`n\ne 2`$，则列数与 $`N`$ 不同。
- 若 $`n=2`$，则末列为 $`(1,1,0)`$，与 $`N`$ 的末列 $`(1,0,0)`$ 不同。

故 $`M\to N`$ 不成立。以下两步则可到达。

```math
(0,0,0)(1,1,1)\xrightarrow{\,2\,}
(0,0,0)(1,1,0)\xrightarrow{\,2\,}
(0,0,0)(1,0,0).
```

### 从矩阵到项

由于 $`M[0]=\varnothing`$，可得 $`E(M[0])=0`$。
另一方面，对任意 $`n\in\mathbb N`$，$`X[n]=\psi_0(\Omega_\omega[n])`$ 都是主项，不会等于 $`0`$。
因此从 $`E(M)`$ 无法一步到达 $`E(M[0])`$。

### 更换下标

若存在 $`\rho:\mathbb N\to\mathbb N`$ 使得对所有非零项 $`A`$ 及 $`n`$ 都有 $`F(A[n])=F(A)[\rho(n)]`$，则 $`F`$ 保持单步。这与第一个反例矛盾。
同样，若假设对所有非空矩阵 $`B`$ 都有 $`E(B[n])=E(B)[\rho(n)]`$，则与第二个反例矛盾。

## Lean 链接

- [具体实例的求值](../../lean/Inverse.lean#L389)
- [一步不可达而两步可达](../../lean/Inverse.lean#L447)
- [双向反例](../../lean/Inverse/Correspondence.lean#L127)
- [否定可交换性](../../lean/Inverse/Correspondence.lean#L150)
