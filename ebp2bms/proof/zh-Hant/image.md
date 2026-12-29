[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/image.md) | [Chinese (Traditional)](../zh-Hant/image.md) | [English](../en/image.md) | [Japanese](../ja/image.md) | [Korean](../ko/image.md)

# 在全體三行矩陣中刻畫像

[主定理一覽](../../README-zh-Hant.md#主定理)

用 $`\mathcal A=\bigcup_{\ell\geq 0}(\mathbb N^3)^\ell`$ 表示全體三行矩陣。
把 $`F`$ 的值視為 $`\mathcal A`$ 的元素時，有

```math
M\in F(\mathcal P)\iff M\in\mathcal S\ \land\ M\ne S.
```

## 證明

### 必要性

設 $`M=F(X)`$。搜索從 $`S`$ 出發，每一步都把矩陣替換為其展開結果，故由[標準三元數列的定義](tss.md#標準三元數列)可知所有候選矩陣都屬於 $`\mathcal S`$。
搜索不會返回 $`S`$ 本身。因此 $`M\in\mathcal S\setminus\{S\}`$。

### 充分性

設 $`M\in\mathcal S`$ 且 $`M\ne S`$。此時 $`M\in\mathcal M`$，故 $`X=E(M)`$ 是可數標準項。
由[雙射](equivalence.md)得 $`F(X)=F(E(M))=M`$。

### 排除端點的理由

在 $`S`$ 中，下標與列值之間存在循環依賴。列號從 $`0`$ 開始計算時，

- $`v_1`$ 通過 $`C_2=B_1`$ 用到列 $`2`$ 的子列的值 $`o_3`$。
- $`o_3`$ 用到 $`v_3`$。
- 由於 $`P_1(3)=0`$ 且 $`U(3)=1`$，$`v_3`$ 用到 $`v_1`$。

因此依賴關係的編號必須滿足 $`h(v_1)\gt h(o_3)\gt h(v_3)\gt h(v_1)`$，產生矛盾。
所以無法對 $`S`$ 本身賦值。

## Lean 鏈接

- [端點無求值結果](../../../Ytosk/lean/Ytosk/Val.lean#L189)
- [到三行矩陣的嵌入及其像](../../lean/Inverse.lean#L1109)
- [像的刻畫](../../lean/Inverse/Correspondence.lean#L182)
