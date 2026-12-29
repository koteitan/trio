[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/rank.md) | [Chinese (Traditional)](../zh-Hant/rank.md) | [English](../en/rank.md) | [Japanese](../ja/rank.md) | [Korean](../ko/rank.md)

# 展開の階数と順序数値の一致

[主定理一覧](../../README-ja.md#主定理)

$`X\in\mathcal P`$、$`M\in\mathcal M`$ に対し、

```math
\mathrm{rk}_{\mathcal M}(F(X))
=\mathrm{rk}_{\mathcal P}(X)
=\lVert X\rVert,\qquad
\mathrm{rk}_{\mathcal M}(M)=\lVert E(M)\rVert.
```

## 証明

整礎な展開関係の階数を、展開先の階数から再帰的に定める。以下では記号を簡単にするため、どちらの階数も $`r`$ と書く。

- $`A`$ が停止しているならば、$`r(A)=0`$。
- それ以外ならば、$`r(A)=\sup\{r(B)+1\mid A\to B\}`$。

したがって $`A\to^+B`$ ならば $`r(B)\lt r(A)`$、$`A\to^*B`$ ならば $`r(B)\leq r(A)`$ となる。

$`X`$ からの展開に関する整礎帰納法で $`r(F(X))=r(X)`$ を示す。
すべての $`X\to Y`$ に対して $`r(F(Y))=r(Y)`$ を仮定する。

### 行列の階数が項の階数以下であること

$`F(X)\to N`$ を任意に取る。[共終性](cofinal.md)により $`X\to Y`$ かつ $`F(Y)\to^*N`$ となる $`Y`$ がある。したがって、

```math
r(N)+1\leq r(F(Y))+1=r(Y)+1\leq r(X).
```

すべての $`N`$ について上限を取れば $`r(F(X))\leq r(X)`$ となる。

### 項の階数が行列の階数以下であること

$`X\to Y`$ を任意に取る。[到達関係の一致](reach.md)により $`F(X)\to^+F(Y)`$ である。したがって、

```math
r(Y)+1=r(F(Y))+1\leq r(F(X)).
```

すべての $`Y`$ について上限を取れば $`r(X)\leq r(F(X))`$ となる。二つの不等式から階数は一致する。

### 項が表す順序数との一致

可算標準項の構成に関する二つの既知の性質を使う。標準項の順序は順序数値の大小と一致し、$`\alpha\lt \lVert X\rVert`$ ならば $`\lVert Y\rVert=\alpha`$ となる標準項 $`Y\lt X`$ がある。

$`X`$ からの展開に関する整礎帰納法で $`r(X)=\lVert X\rVert`$ を示す。

- $`X=0`$ ならば、両辺とも $`0`$ である。
- $`X\ne 0`$ とする。
  - すべての $`n`$ に対し $`r(X[n])=\lVert X[n]\rVert\lt \lVert X\rVert`$ である。後続順序数の上限を取ると $`r(X)\leq\lVert X\rVert`$ となる。
  - 任意の $`\alpha\lt \lVert X\rVert`$ に対して、上の性質から $`Y\lt X`$ を取る。基本列の共終性により $`Y\leq X[n]`$ となる $`n`$ がある。従って $`\alpha=\lVert Y\rVert\leq\lVert X[n]\rVert=r(X[n])\lt r(X)`$ となる。これがすべての $`\alpha\lt \lVert X\rVert`$ で成り立つので $`\lVert X\rVert\leq r(X)`$ である。

最後に $`X=E(M)`$ を代入し、$`F(E(M))=M`$ を使う。

## lean へのリンク

- [行列の展開規約の違いと階数](../../lean/Inverse.lean#L232)
- [二つの不等式による階数保存](../../lean/Inverse.lean#L579)
- [階数と順序数値の一致](../../lean/Inverse/Correspondence.lean#L115)
- [可算標準項の階数と順序数値](https://github.com/koteitan/googology-lean/blob/main/Googology/Notation/ExBuchholz/RankVal.lean#L26)
