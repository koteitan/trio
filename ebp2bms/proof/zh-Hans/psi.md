[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/psi.md) | [Chinese (Traditional)](../zh-Hant/psi.md) | [English](../en/psi.md) | [Japanese](../ja/psi.md) | [Korean](../ko/psi.md)

# 扩展 Buchholz ψ 函数对应的序数记号的定义

[概述](../../README-zh-Hans.md) · [三元数列系统](tss.md) · [翻译映射](translation.md) · [主定理一览](../../README-zh-Hans.md#主定理)

序数上的坍缩函数 $`\psi_v(\alpha)`$ 采用 Denis Maksudov 的扩展。
项、序、标准形及基本序列遵循 P進大好きbot 的《[扩展 Buchholz OCF 对应的序数记号](https://googology.fandom.com/ja/wiki/ユーザーブログ:P進大好きbot/拡張Buchholz_OCFに伴う順序数表記)》。
将原文中的 $`()`$ 记为 $`0`$，$`\langle A,B\rangle`$ 记为 $`\psi_A(B)`$，$`(X_1,\ldots,X_m)`$ 记为 $`X_1+\cdots+X_m`$。

## 坍缩函数

令 $`\Omega_0=1`$，当 $`v\gt 0`$ 时，令 $`\Omega_v`$ 为基数为 $`\aleph_v`$ 的最小序数。
通过对序数 $`\alpha`$ 的超限递归，将满足下列条件的最小集合定义为 $`C_v(\alpha)`$。

- 若 $`\xi\lt \Omega_v`$，则 $`\xi\in C_v(\alpha)`$。
- 若 $`\xi,\eta\in C_v(\alpha)`$，则 $`\xi+\eta\in C_v(\alpha)`$。
- 若 $`u,\xi\in C_v(\alpha)`$ 且 $`\xi\lt \alpha`$，则 $`\psi_u(\xi)\in C_v(\alpha)`$。

此时令 $`\psi_v(\alpha)=\min\{\gamma\mid\gamma\notin C_v(\alpha)\}`$。下标 $`u`$ 也在闭包内生成。

## 项与序

对项的集合 $`T`$ 和主项的集合 $`P`$ 作如下归纳定义。

- $`0\in T`$。
- 若 $`A,B\in T`$，则 $`\psi_A(B)\in P`$。
- 若 $`m\geq 1`$ 且 $`X_1,\ldots,X_m\in P`$，则 $`X_1+\cdots+X_m\in T`$。

空和记为 $`0`$。采用简写 $`\underline 0=0`$、$`1=\psi_0(0)`$、$`\omega=\psi_0(1)`$、$`\Omega_A=\psi_A(0)`$，将 $`1`$ 连写 $`n`$ 次得到的项记为 $`\underline n`$。
项 $`X`$ 表示的序数 $`\lVert X\rVert`$ 定义如下。

- $`\lVert 0\rVert=0`$。
- 若 $`X=\psi_A(B)+R`$，则 $`\lVert X\rVert=\psi_{\lVert A\rVert}(\lVert B\rVert)+\lVert R\rVert`$。

对 $`X,Y\in T`$，递归定义 $`X\lt Y`$。

- 若 $`X=0`$，则 $`X\lt Y\iff Y\ne 0`$。
- 若 $`X\ne 0`$ 且 $`Y=0`$，则 $`X\lt Y`$ 为假。
- 设 $`X=\psi_A(B)+R`$ 且 $`Y=\psi_C(D)+S`$。
  - 若 $`A\ne C`$，则 $`X\lt Y\iff A\lt C`$。
  - 若 $`A=C`$ 且 $`B\ne D`$，则 $`X\lt Y\iff B\lt D`$。
  - 若 $`A=C`$ 且 $`B=D`$，则 $`X\lt Y\iff R\lt S`$。

## 标准形

对 $`U,X\in T`$，递归定义分量的集合 $`G_U(X)`$。

- 若 $`X=0`$，则 $`G_U(X)=\varnothing`$。
- 设 $`X=\psi_A(B)+R`$。
  - 若 $`A\lt U`$，则 $`G_U(X)=G_U(R)`$。
  - 若 $`U\leq A`$，则 $`G_U(X)=\{B\}\cup G_U(B)\cup G_U(A)\cup G_U(R)`$。

标准项的集合 $`\mathrm{OT}`$ 定义如下。

- $`0\in\mathrm{OT}`$。
- 主项 $`\psi_A(B)`$ 是标准项当且仅当 $`A,B\in\mathrm{OT}`$ 且 $`\forall Z\in G_A(B),\ Z\lt B`$。
- 主项的和 $`X_1+\cdots+X_m`$ 是标准项当且仅当每个 $`X_i`$ 都是标准项且 $`X_1\geq\cdots\geq X_m`$。

待翻译的项全体为 $`\mathcal P=\{X\in\mathrm{OT}\mid X\lt \Omega_1\}`$。例如，$`\Omega_1`$ 可在参数中出现，但 $`\Omega_1`$ 本身不属于 $`\mathcal P`$。

## 基本序列

对 $`X,Y\in T`$，如下定义 $`\mathrm{dom}(X)`$ 和 $`X[Y]`$。
以下简记 $`d(X)=\mathrm{dom}(X)`$。求和符号表示项序列的拼接。

- 若 $`X=0`$，则 $`d(X)=0`$，$`X[Y]=0`$。
- 若 $`X=Q+R`$、$`Q\in P`$、$`R\ne 0`$，则 $`d(X)=d(R)`$，$`X[Y]=Q+R[Y]`$。
- 设 $`X=\psi_A(B)`$。
  - 设 $`d(B)=0`$。
    - 若 $`d(A)=0`$，则 $`d(X)=X`$，$`X[Y]=0`$。
    - 若 $`d(A)=1`$，则 $`d(X)=X`$，$`X[Y]=Y`$。
    - 若 $`d(A)\notin\{0,1\}`$，则 $`d(X)=d(A)`$，$`X[Y]=\psi_{A[Y]}(0)`$。
  - 若 $`d(B)=1`$，则令 $`d(X)=\omega`$。
    - 若 $`Y=\underline n`$，则 $`X[Y]=\underbrace{\psi_A(B[0])+\cdots+\psi_A(B[0])}_{n\text{ 项}}`$。
    - 否则，$`X[Y]=0`$。
  - 若 $`d(B)=\omega`$，则 $`d(X)=\omega`$，$`X[Y]=\psi_A(B[Y])`$。
  - 设 $`d(B)\notin\{0,1,\omega\}`$。
    - 若 $`d(B)\lt X`$，则 $`d(X)=d(B)`$，$`X[Y]=\psi_A(B[Y])`$。
    - 若 $`X\leq d(B)`$，则令 $`d(X)=\omega`$。将 $`d(B)`$ 的首个主项的下标记为 $`Z`$，并令 $`U=Z[0]`$。
      - 定义 $`W_0=\psi_U(0)`$，$`W_{n+1}=\psi_U(B[W_n])`$。
      - 若 $`Y=\underline n`$，则 $`X[Y]=\psi_A(B[W_n])`$。
      - 否则，$`X[Y]=\psi_A(B[W_0])`$。

将 $`X\in\mathcal P`$ 按自然数 $`n`$ 展开的结果记为 $`X[n]`$。在 $`0`$ 处停止。

- 若 $`d(X)=1`$，则对于任意 $`n`$ 均有 $`X[n]=X[\underline 0]`$。
- 若 $`d(X)=\omega`$，则 $`X[n]=X[\underline n]`$。

例如 $`\omega[n]=\underline n`$，$`(\omega+1)[n]=\omega`$。
