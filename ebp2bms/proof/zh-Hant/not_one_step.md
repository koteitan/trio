[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/not_one_step.md) | [Chinese (Traditional)](../zh-Hant/not_one_step.md) | [English](../en/not_one_step.md) | [Japanese](../ja/not_one_step.md) | [Korean](../ko/not_one_step.md)

# 單步保持性及與展開可交換性的反例

[主定理一覽](../../README-zh-Hant.md#主定理)

對 $`F`$ 和 $`E`$ 而言，一步展開都不一定映為一步展開。
因此，也無法通過統一更換展開下標使翻譯與展開可交換。

## 證明

使用以下兩對對象。

```math
\begin{aligned}
X&=\psi_0(\Omega_\omega), & M&=F(X)=(0,0,0)(1,1,1),\cr
Y&=\omega, & N&=F(Y)=(0,0,0)(1,0,0).
\end{aligned}
```

### 從項到矩陣

由於 $`\mathrm{dom}(\omega)=\omega`$，$`\omega[0]=0`$，可得 $`\Omega_\omega[0]=\psi_0(0)=1`$。
因此 $`X[0]=\psi_0(1)=\omega=Y`$。

另一方面，對於 $`M`$ 的末列有 $`t=2`$，$`p=0`$，故 $`M[n]`$ 是將 $`(j,j,0)`$ 按 $`j=0,\ldots,n-1`$ 的順序排列所得的矩陣。

- 若 $`n\ne 2`$，則列數與 $`N`$ 不同。
- 若 $`n=2`$，則末列為 $`(1,1,0)`$，與 $`N`$ 的末列 $`(1,0,0)`$ 不同。

故 $`M\to N`$ 不成立。以下兩步則可到達。

```math
(0,0,0)(1,1,1)\xrightarrow{\,2\,}
(0,0,0)(1,1,0)\xrightarrow{\,2\,}
(0,0,0)(1,0,0).
```

### 從矩陣到項

由於 $`M[0]=\varnothing`$，可得 $`E(M[0])=0`$。
另一方面，對任意 $`n\in\mathbb N`$，$`X[n]=\psi_0(\Omega_\omega[n])`$ 都是主項，不會等於 $`0`$。
因此從 $`E(M)`$ 無法一步到達 $`E(M[0])`$。

### 更換下標

若存在 $`\rho:\mathbb N\to\mathbb N`$ 使得對所有非零項 $`A`$ 及 $`n`$ 都有 $`F(A[n])=F(A)[\rho(n)]`$，則 $`F`$ 保持單步。這與第一個反例矛盾。
同樣，若假設對所有非空矩陣 $`B`$ 都有 $`E(B[n])=E(B)[\rho(n)]`$，則與第二個反例矛盾。

## Lean 鏈接

- [具體實例的求值](../../lean/Inverse.lean#L389)
- [一步不可達而兩步可達](../../lean/Inverse.lean#L447)
- [雙向反例](../../lean/Inverse/Correspondence.lean#L127)
- [否定可交換性](../../lean/Inverse/Correspondence.lean#L150)
