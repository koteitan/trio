[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/equivalence.md) | [Chinese (Traditional)](../zh-Hant/equivalence.md) | [English](../en/equivalence.md) | [Japanese](../ja/equivalence.md) | [Korean](../ko/equivalence.md)

# 翻译映射与求值映射的双射性

[主定理一览](../../README-zh-Hans.md#主定理)

$`F:\mathcal P\to\mathcal M`$ 与 $`E:\mathcal M\to\mathcal P`$ 互为逆映射。

```math
E\circ F=\mathrm{id}_{\mathcal P},\qquad F\circ E=\mathrm{id}_{\mathcal M}.
```

## 证明

由[求值定理](complete.md)唯一确定 $`E(M)\in\mathcal P`$，由[搜索定理](graph.md)唯一确定 $`F(X)\in\mathcal M`$。
对同一个等价式 $`F(X)=M\iff E(M)=X`$ 分别使用两个方向。

- 对 $`X\in\mathcal P`$，令 $`M=F(X)`$。左边成立，由右边得 $`E(F(X))=X`$。
- 对 $`M\in\mathcal M`$，令 $`X=E(M)`$。右边成立，由左边得 $`F(E(M))=M`$。

若 $`F(X)=F(Y)`$，对两边作用 $`E`$ 即得 $`X=Y`$，故 $`F`$ 是单射。
对任意 $`M\in\mathcal M`$，$`E(M)`$ 是其原像，故 $`F`$ 是满射。对 $`E`$ 同理。

特别地，由 $`E(\varnothing)=0`$ 得到 $`F(0)=\varnothing`$。

## Lean 链接

- [双射](../../lean/Inverse/Correspondence.lean#L57)
- [双向往返](../../lean/Inverse/Correspondence.lean#L69)
- [带逆映射的对应](../../lean/Inverse/Correspondence.lean#L78)
