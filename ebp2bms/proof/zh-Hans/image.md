[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/image.md) | [Chinese (Traditional)](../zh-Hant/image.md) | [English](../en/image.md) | [Japanese](../ja/image.md) | [Korean](../ko/image.md)

# 在全体三行矩阵中刻画像

[主定理一览](../../README-zh-Hans.md#主定理)

用 $`\mathcal A=\bigcup_{\ell\geq 0}(\mathbb N^3)^\ell`$ 表示全体三行矩阵。
把 $`F`$ 的值视为 $`\mathcal A`$ 的元素时，有

```math
M\in F(\mathcal P)\iff M\in\mathcal S\ \land\ M\ne S.
```

## 证明

### 必要性

设 $`M=F(X)`$。搜索从 $`S`$ 出发，每一步都把矩阵替换为其展开结果，故由[标准三元数列的定义](tss.md#标准三元数列)可知所有候选矩阵都属于 $`\mathcal S`$。
搜索不会返回 $`S`$ 本身。因此 $`M\in\mathcal S\setminus\{S\}`$。

### 充分性

设 $`M\in\mathcal S`$ 且 $`M\ne S`$。此时 $`M\in\mathcal M`$，故 $`X=E(M)`$ 是可数标准项。
由[双射](equivalence.md)得 $`F(X)=F(E(M))=M`$。

### 排除端点的理由

在 $`S`$ 中，下标与列值之间存在循环依赖。列号从 $`0`$ 开始计算时，

- $`v_1`$ 通过 $`C_2=B_1`$ 用到列 $`2`$ 的子列的值 $`o_3`$。
- $`o_3`$ 用到 $`v_3`$。
- 由于 $`P_1(3)=0`$ 且 $`U(3)=1`$，$`v_3`$ 用到 $`v_1`$。

因此依赖关系的编号必须满足 $`h(v_1)\gt h(o_3)\gt h(v_3)\gt h(v_1)`$，产生矛盾。
所以无法对 $`S`$ 本身赋值。

## Lean 链接

- [端点无求值结果](../../../Ytosk/lean/Ytosk/Val.lean#L189)
- [到三行矩阵的嵌入及其像](../../lean/Inverse.lean#L1109)
- [像的刻画](../../lean/Inverse/Correspondence.lean#L182)
