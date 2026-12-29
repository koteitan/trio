[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/tss.md) | [Chinese (Traditional)](../zh-Hant/tss.md) | [English](../en/tss.md) | [Japanese](../ja/tss.md) | [Korean](../ko/tss.md)

# 三元数列系统的定义

[概述](../../README-zh-Hans.md) · [扩展 Buchholz ψ 函数](psi.md) · [翻译映射](translation.md) · [主定理一览](../../README-zh-Hans.md#主定理)

三元数列系统是将 BashicuHyudora 的 Bashicu 矩阵系统第 $`4`$ 版（BM4）限制为三行所得的系统。
父列与展开的公式遵循 Koteitan 的《[Bashicu 矩阵的数学定义](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義)》。这里用 $`n`$ 表示实际的复制次数，允许 $`n=0`$。

以自然数三元组为列，将这些列组成的有限序列记为 $`M=C_0\cdots C_{\ell-1}`$。
记 $`C_i=(a_{0i},a_{1i},a_{2i})`$。列号和行号均从 $`0`$ 开始。空矩阵记为 $`\varnothing`$。

## 父列与祖先列

列 $`i`$ 在第 $`r`$ 行的父列 $`P_r(i)`$ 定义如下。

- 若 $`r=0`$，按 $`i-1,i-2,\ldots,0`$ 的顺序检查，把首个满足 $`a_{0j}\lt a_{0i}`$ 的列 $`j`$ 记为 $`P_0(i)`$。
- 若 $`r\gt 0`$，按 $`P_{r-1}(i),P_{r-1}^2(i),\ldots`$ 的顺序检查，把首个满足 $`a_{rj}\lt a_{ri}`$ 的列 $`j`$ 记为 $`P_r(i)`$。
- 若无这样的列，则令 $`P_r(i)=\bot`$。到达 $`\bot`$ 时结束搜索。

若存在满足 $`j=P_r^k(i)`$ 的 $`k\geq 0`$，则记 $`j\preceq_r i`$。特别地，$`i\preceq_r i`$。

## 展开

设复制次数为 $`n\in\mathbb N`$。将区间 $`[p,q)`$ 中各列排列而成的矩阵记为 $`M[p:q]`$，矩阵的拼接记为 $`\mathbin{\frown}`$。

- 若 $`M=\varnothing`$，则停止。
- 当 $`M\ne\varnothing`$ 时，令 $`x=\ell-1`$。
  - 若 $`C_x=(0,0,0)`$，则 $`M[n]=M[0:x]`$。
  - 若 $`C_x\ne(0,0,0)`$，则令 $`t=\max\{r\mid a_{rx}\gt 0\}`$，$`p=P_t(x)`$。
    - 若 $`p=\bot`$，则 $`M[n]=M[0:x]`$。
    - 若 $`p\ne\bot`$，则将 $`M[p:x]`$ 复制 $`n`$ 次。第 $`k`$ 个副本 $`B_k`$ 中对应于列 $`i`$ 的第 $`r`$ 行分量 $`b_{ri}^{(k)}`$，对 $`p\leq i\lt x`$、$`0\leq k\lt n`$ 定义如下。
      - 若 $`r\lt t`$ 且 $`p\preceq_r i`$，则 $`b_{ri}^{(k)}=a_{ri}+k(a_{rx}-a_{rp})`$。
      - 否则，$`b_{ri}^{(k)}=a_{ri}`$。
      - $`M[n]=M[0:p]\mathbin{\frown}B_0\mathbin{\frown}\cdots\mathbin{\frown}B_{n-1}`$。特别地，$`M[0]=M[0:p]`$。

例如，当 $`M=(0,0,0)(1,1,1)`$ 时，$`t=2`$，$`p=0`$。
因此 $`M[3]=(0,0,0)(1,1,0)(2,2,0)`$。

## 标准三元数列

令端点为 $`S=(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0)`$。该端点也记为 $`\mathrm{SRO}`$。
将标准三元数列的集合 $`\mathcal S`$ 定义为满足下列条件的最小集合。

- $`S\in\mathcal S`$。
- 若 $`M\in\mathcal S`$ 且 $`M\ne\varnothing`$，则对所有 $`n\in\mathbb N`$ 均有 $`M[n]\in\mathcal S`$。

令翻译的目标集合为 $`\mathcal M=\mathcal S\setminus\{S\}`$。由于 $`S[0]=(0,0,0)`$，故 $`\varnothing\in\mathcal M`$。
矩阵的序 $`\lt _{\mathrm{lex}}`$ 为字典序。各列内部依次比较第 $`0`$、第 $`1`$、第 $`2`$ 行，各列之间从左到右比较。真前缀较小。
