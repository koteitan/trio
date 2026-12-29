[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/equivalence.md) | [Chinese (Traditional)](../zh-Hant/equivalence.md) | [English](../en/equivalence.md) | [Japanese](../ja/equivalence.md) | [Korean](../ko/equivalence.md)

# 翻譯映射與求值映射的雙射性

[主定理一覽](../../README-zh-Hant.md#主定理)

$`F:\mathcal P\to\mathcal M`$ 與 $`E:\mathcal M\to\mathcal P`$ 互為逆映射。

```math
E\circ F=\mathrm{id}_{\mathcal P},\qquad F\circ E=\mathrm{id}_{\mathcal M}.
```

## 證明

由[求值定理](complete.md)唯一確定 $`E(M)\in\mathcal P`$，由[搜索定理](graph.md)唯一確定 $`F(X)\in\mathcal M`$。
對同一個等價式 $`F(X)=M\iff E(M)=X`$ 分別使用兩個方向。

- 對 $`X\in\mathcal P`$，令 $`M=F(X)`$。左邊成立，由右邊得 $`E(F(X))=X`$。
- 對 $`M\in\mathcal M`$，令 $`X=E(M)`$。右邊成立，由左邊得 $`F(E(M))=M`$。

若 $`F(X)=F(Y)`$，對兩邊作用 $`E`$ 即得 $`X=Y`$，故 $`F`$ 是單射。
對任意 $`M\in\mathcal M`$，$`E(M)`$ 是其原像，故 $`F`$ 是滿射。對 $`E`$ 同理。

特別地，由 $`E(\varnothing)=0`$ 得到 $`F(0)=\varnothing`$。

## Lean 鏈接

- [雙射](../../lean/Inverse/Correspondence.lean#L57)
- [雙嚮往返](../../lean/Inverse/Correspondence.lean#L69)
- [帶逆映射的對應](../../lean/Inverse/Correspondence.lean#L78)
