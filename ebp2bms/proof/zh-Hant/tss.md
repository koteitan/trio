[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/tss.md) | [Chinese (Traditional)](../zh-Hant/tss.md) | [English](../en/tss.md) | [Japanese](../ja/tss.md) | [Korean](../ko/tss.md)

# 三元數列系統的定義

[概述](../../README-zh-Hant.md) · [擴展 Buchholz ψ 函數](psi.md) · [翻譯映射](translation.md) · [主定理一覽](../../README-zh-Hant.md#主定理)

三元數列系統是將 BashicuHyudora 的 Bashicu 矩陣系統第 $`4`$ 版（BM4）限制為三行所得的系統。
父列與展開的公式遵循 Koteitan 的《[Bashicu 矩陣的數學定義](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義)》。這裡用 $`n`$ 表示實際的複製次數，允許 $`n=0`$。

以自然數三元組為列，將這些列組成的有限序列記為 $`M=C_0\cdots C_{\ell-1}`$。
記 $`C_i=(a_{0i},a_{1i},a_{2i})`$。列號和行號均從 $`0`$ 開始。空矩陣記為 $`\varnothing`$。

## 父列與祖先列

列 $`i`$ 在第 $`r`$ 行的父列 $`P_r(i)`$ 定義如下。

- 若 $`r=0`$，按 $`i-1,i-2,\ldots,0`$ 的順序檢查，把首個滿足 $`a_{0j}\lt a_{0i}`$ 的列 $`j`$ 記為 $`P_0(i)`$。
- 若 $`r\gt 0`$，按 $`P_{r-1}(i),P_{r-1}^2(i),\ldots`$ 的順序檢查，把首個滿足 $`a_{rj}\lt a_{ri}`$ 的列 $`j`$ 記為 $`P_r(i)`$。
- 若無這樣的列，則令 $`P_r(i)=\bot`$。到達 $`\bot`$ 時結束搜索。

若存在滿足 $`j=P_r^k(i)`$ 的 $`k\geq 0`$，則記 $`j\preceq_r i`$。特別地，$`i\preceq_r i`$。

## 展開

設複製次數為 $`n\in\mathbb N`$。將區間 $`[p,q)`$ 中各列排列而成的矩陣記為 $`M[p:q]`$，矩陣的拼接記為 $`\mathbin{\frown}`$。

- 若 $`M=\varnothing`$，則停止。
- 當 $`M\ne\varnothing`$ 時，令 $`x=\ell-1`$。
  - 若 $`C_x=(0,0,0)`$，則 $`M[n]=M[0:x]`$。
  - 若 $`C_x\ne(0,0,0)`$，則令 $`t=\max\{r\mid a_{rx}\gt 0\}`$，$`p=P_t(x)`$。
    - 若 $`p=\bot`$，則 $`M[n]=M[0:x]`$。
    - 若 $`p\ne\bot`$，則將 $`M[p:x]`$ 複製 $`n`$ 次。第 $`k`$ 個副本 $`B_k`$ 中對應於列 $`i`$ 的第 $`r`$ 行分量 $`b_{ri}^{(k)}`$，對 $`p\leq i\lt x`$、$`0\leq k\lt n`$ 定義如下。
      - 若 $`r\lt t`$ 且 $`p\preceq_r i`$，則 $`b_{ri}^{(k)}=a_{ri}+k(a_{rx}-a_{rp})`$。
      - 否則，$`b_{ri}^{(k)}=a_{ri}`$。
      - $`M[n]=M[0:p]\mathbin{\frown}B_0\mathbin{\frown}\cdots\mathbin{\frown}B_{n-1}`$。特別地，$`M[0]=M[0:p]`$。

例如，當 $`M=(0,0,0)(1,1,1)`$ 時，$`t=2`$，$`p=0`$。
因此 $`M[3]=(0,0,0)(1,1,0)(2,2,0)`$。

## 標準三元數列

令端點為 $`S=(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0)`$。該端點也記為 $`\mathrm{SRO}`$。
將標準三元數列的集合 $`\mathcal S`$ 定義為滿足下列條件的最小集合。

- $`S\in\mathcal S`$。
- 若 $`M\in\mathcal S`$ 且 $`M\ne\varnothing`$，則對所有 $`n\in\mathbb N`$ 均有 $`M[n]\in\mathcal S`$。

令翻譯的目標集合為 $`\mathcal M=\mathcal S\setminus\{S\}`$。由於 $`S[0]=(0,0,0)`$，故 $`\varnothing\in\mathcal M`$。
矩陣的序 $`\lt _{\mathrm{lex}}`$ 為字典序。各列內部依次比較第 $`0`$、第 $`1`$、第 $`2`$ 行，各列之間從左到右比較。真前綴較小。
