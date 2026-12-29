[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/not_one_step.md) | [Chinese (Traditional)](../zh-Hant/not_one_step.md) | [English](../en/not_one_step.md) | [Japanese](../ja/not_one_step.md) | [Korean](../ko/not_one_step.md)

# 一手の保存と展開との可換性への反例

[主定理一覧](../../README-ja.md#主定理)

$`F`$ と $`E`$ のどちらについても、一手の展開が常に一手の展開に移るとは限らない。
したがって、展開の添字を一律に付け替えて翻訳と展開を可換にすることもできない。

## 証明

次の二組を用いる。

```math
\begin{aligned}
X&=\psi_0(\Omega_\omega), & M&=F(X)=(0,0,0)(1,1,1),\cr
Y&=\omega, & N&=F(Y)=(0,0,0)(1,0,0).
\end{aligned}
```

### 項から行列へ

$`\mathrm{dom}(\omega)=\omega`$、$`\omega[0]=0`$ なので、$`\Omega_\omega[0]=\psi_0(0)=1`$ となる。
したがって $`X[0]=\psi_0(1)=\omega=Y`$ である。

一方、$`M`$ の最後の列では $`t=2`$、$`p=0`$ となるので、$`M[n]`$ は $`(j,j,0)`$ を $`j=0,\ldots,n-1`$ の順に並べた行列である。

- $`n\ne 2`$ ならば、列数が $`N`$ と異なる。
- $`n=2`$ ならば、末尾が $`(1,1,0)`$ となり、$`N`$ の末尾 $`(1,0,0)`$ と異なる。

ゆえに $`M\to N`$ は成立しない。次のように二手ならば届く。

```math
(0,0,0)(1,1,1)\xrightarrow{\,2\,}
(0,0,0)(1,1,0)\xrightarrow{\,2\,}
(0,0,0)(1,0,0).
```

### 行列から項へ

$`M[0]=\varnothing`$ なので、$`E(M[0])=0`$ である。
一方、任意の $`n\in\mathbb N`$ に対して $`X[n]=\psi_0(\Omega_\omega[n])`$ は主項であり、$`0`$ にはならない。
従って $`E(M)`$ から一手で $`E(M[0])`$ には到達できない。

### 添字の付け替え

もし $`\rho:\mathbb N\to\mathbb N`$ によって、すべての非零項 $`A`$ と $`n`$ で $`F(A[n])=F(A)[\rho(n)]`$ が成立すれば、$`F`$ は一手を保存する。これは最初の反例に矛盾する。
同様に、すべての空でない行列 $`B`$ で $`E(B[n])=E(B)[\rho(n)]`$ が成立すると仮定すれば、二番目の反例に矛盾する。

## lean へのリンク

- [具体例の評価](../../lean/Inverse.lean#L389)
- [一手では届かず二手で届くこと](../../lean/Inverse.lean#L447)
- [両方向の反例](../../lean/Inverse/Correspondence.lean#L127)
- [可換性の否定](../../lean/Inverse/Correspondence.lean#L150)
