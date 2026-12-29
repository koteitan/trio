[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/equivalence.md) | [Chinese (Traditional)](../zh-Hant/equivalence.md) | [English](../en/equivalence.md) | [Japanese](../ja/equivalence.md) | [Korean](../ko/equivalence.md)

# 翻訳写像と評価写像の全単射

[主定理一覧](../../README-ja.md#主定理)

$`F:\mathcal P\to\mathcal M`$ と $`E:\mathcal M\to\mathcal P`$ は互いに逆写像である。

```math
E\circ F=\mathrm{id}_{\mathcal P},\qquad F\circ E=\mathrm{id}_{\mathcal M}.
```

## 証明

[評価の定理](complete.md)により $`E(M)\in\mathcal P`$ が一意に定まり、[探索の定理](graph.md)により $`F(X)\in\mathcal M`$ が一意に定まる。
同じ同値式 $`F(X)=M\iff E(M)=X`$ を二通りに使う。

- $`X\in\mathcal P`$ に対し、$`M=F(X)`$ とおく。左辺は成立するので、右辺から $`E(F(X))=X`$。
- $`M\in\mathcal M`$ に対し、$`X=E(M)`$ とおく。右辺は成立するので、左辺から $`F(E(M))=M`$。

$`F(X)=F(Y)`$ ならば両辺に $`E`$ を作用させると $`X=Y`$ となり、$`F`$ は単射である。
任意の $`M\in\mathcal M`$ に対して $`E(M)`$ が原像なので $`F`$ は全射である。$`E`$ についても同様である。

特に $`E(\varnothing)=0`$ から $`F(0)=\varnothing`$ を得る。

## lean へのリンク

- [全単射](../../lean/Inverse/Correspondence.lean#L57)
- [両方向の往復](../../lean/Inverse/Correspondence.lean#L69)
- [逆写像を備えた対応](../../lean/Inverse/Correspondence.lean#L78)
