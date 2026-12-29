[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/reach.md) | [Chinese (Traditional)](../zh-Hant/reach.md) | [English](../en/reach.md) | [Japanese](../ja/reach.md) | [Korean](../ko/reach.md)

# 有限回の展開による到達関係の一致

[主定理一覧](../../README-ja.md#主定理)

$`X,Y\in\mathcal P`$、$`M,N\in\mathcal M`$ とする。

```math
X\to^+Y\iff F(X)\to^+F(Y),\qquad
M\to^+N\iff E(M)\to^+E(N).
```

## 証明

### 項の到達関係

$`X\to^+Y`$ ならば、各展開で項が真に小さくなるので $`Y\lt X`$ である。
逆に $`Y\lt X`$ とし、$`X`$ に関する整礎帰納法を用いる。基本列の共終性から $`Y\leq X[n]`$ となる $`n`$ を取る。

- $`Y=X[n]`$ ならば、$`X\to Y`$。
- $`Y\lt X[n]`$ ならば、$`X[n]\lt X`$ なので帰納法の仮定から $`X[n]\to^+Y`$。先頭に $`X\to X[n]`$ を付ける。

よって $`X\to^+Y\iff Y\lt X`$ である。

### 行列の到達関係

$`M\to^+N`$ ならば、[下降性](complete.md)から $`E(N)\lt E(M)`$ である。
逆に $`E(N)\lt E(M)`$ ならば、[順序の一致](order.md)から $`N\lt _{\mathrm{lex}}M`$ であり、その証明で構成した経路により $`M\to^+N`$ となる。

### 二つの関係の比較

以上から $`M\to^+N\iff E(N)\lt E(M)\iff E(M)\to^+E(N)`$ となる。
$`M=F(X)`$、$`N=F(Y)`$ とおき、[往復の等式](equivalence.md)を使えばもう一方も従う。
この議論は二つの経路の長さが等しいことを要求しない。

## lean へのリンク

- [行列の到達関係](../../lean/Inverse.lean#L514)
- [項の到達関係](../../lean/Inverse.lean#L536)
- [項から行列へ](../../lean/Inverse/Correspondence.lean#L81)
- [行列から項へ](../../lean/Inverse/Correspondence.lean#L97)
