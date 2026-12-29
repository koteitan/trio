[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/cofinal.md) | [Chinese (Traditional)](../zh-Hant/cofinal.md) | [English](../en/cofinal.md) | [Japanese](../ja/cofinal.md) | [Korean](../ko/cofinal.md)

# 双方向の共終性

[主定理一覧](../../README-ja.md#主定理)

$`X,Y\in\mathcal P`$、$`M,N\in\mathcal M`$ とする。次の二つが成立する。

- $`F(X)\to N`$ ならば、ある $`Y`$ について $`X\to Y`$ かつ $`F(Y)\to^*N`$。
- $`E(M)\to Y`$ ならば、ある $`N`$ について $`M\to N`$ かつ $`E(N)\to^*Y`$。

すなわち、翻訳先で一手進んだ点には、翻訳元で一手進んでから翻訳しても、そこからさらに有限回進めば届く。

## 証明

### 項から行列へ

$`F(X)\to N`$ とする。$`Z=E(N)`$ とおく。[全単射](equivalence.md)と[下降性](complete.md)から、

```math
F(Z)=N,\qquad Z\lt E(F(X))=X.
```

基本列の共終性により、$`Z\leq X[n]`$ となる $`n`$ を取る。$`Y=X[n]`$ とおくと $`X\to Y`$ である。

- $`Z=Y`$ ならば、$`F(Y)=N`$ であり、零手で届く。
- $`Z\lt Y`$ ならば、[到達関係の一致](reach.md)から $`F(Y)\to^+F(Z)=N`$ となる。

### 行列から項へ

$`E(M)\to Y`$ とする。[到達関係の一致](reach.md)と $`F(E(M))=M`$ から $`M\to^+F(Y)`$ が従う。
正の長さの経路なので、その最初の一手を切り出せる。

```math
M\to N\to^*F(Y).
```

- $`N=F(Y)`$ ならば、$`E(N)=Y`$。
- $`N\to^+F(Y)`$ ならば、再び到達関係の一致を使って $`E(N)\to^+E(F(Y))=Y`$。

どちらの場合も $`E(N)\to^*Y`$ である。

## lean へのリンク

- [項の基本列から展開先を選ぶ補題](../../lean/Inverse.lean#L562)
- [両方向の共終性](../../lean/Inverse/Correspondence.lean#L101)
