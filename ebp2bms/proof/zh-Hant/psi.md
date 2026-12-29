[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/psi.md) | [Chinese (Traditional)](../zh-Hant/psi.md) | [English](../en/psi.md) | [Japanese](../ja/psi.md) | [Korean](../ko/psi.md)

# 擴展 Buchholz ψ 函數對應的序數記號的定義

[概述](../../README-zh-Hant.md) · [三元數列系統](tss.md) · [翻譯映射](translation.md) · [主定理一覽](../../README-zh-Hant.md#主定理)

序數上的坍縮函數 $`\psi_v(\alpha)`$ 採用 Denis Maksudov 的擴展。
項、序、標準形及基本序列遵循 P進大好きbot 的《[擴展 Buchholz OCF 對應的序數記號](https://googology.fandom.com/ja/wiki/ユーザーブログ:P進大好きbot/拡張Buchholz_OCFに伴う順序数表記)》。
將原文中的 $`()`$ 記為 $`0`$，$`\langle A,B\rangle`$ 記為 $`\psi_A(B)`$，$`(X_1,\ldots,X_m)`$ 記為 $`X_1+\cdots+X_m`$。

## 坍縮函數

令 $`\Omega_0=1`$，當 $`v\gt 0`$ 時，令 $`\Omega_v`$ 為基數為 $`\aleph_v`$ 的最小序數。
通過對序數 $`\alpha`$ 的超限遞歸，將滿足下列條件的最小集合定義為 $`C_v(\alpha)`$。

- 若 $`\xi\lt \Omega_v`$，則 $`\xi\in C_v(\alpha)`$。
- 若 $`\xi,\eta\in C_v(\alpha)`$，則 $`\xi+\eta\in C_v(\alpha)`$。
- 若 $`u,\xi\in C_v(\alpha)`$ 且 $`\xi\lt \alpha`$，則 $`\psi_u(\xi)\in C_v(\alpha)`$。

此時令 $`\psi_v(\alpha)=\min\{\gamma\mid\gamma\notin C_v(\alpha)\}`$。下標 $`u`$ 也在閉包內生成。

## 項與序

對項的集合 $`T`$ 和主項的集合 $`P`$ 作如下歸納定義。

- $`0\in T`$。
- 若 $`A,B\in T`$，則 $`\psi_A(B)\in P`$。
- 若 $`m\geq 1`$ 且 $`X_1,\ldots,X_m\in P`$，則 $`X_1+\cdots+X_m\in T`$。

空和記為 $`0`$。採用簡寫 $`\underline 0=0`$、$`1=\psi_0(0)`$、$`\omega=\psi_0(1)`$、$`\Omega_A=\psi_A(0)`$，將 $`1`$ 連寫 $`n`$ 次得到的項記為 $`\underline n`$。
項 $`X`$ 表示的序數 $`\lVert X\rVert`$ 定義如下。

- $`\lVert 0\rVert=0`$。
- 若 $`X=\psi_A(B)+R`$，則 $`\lVert X\rVert=\psi_{\lVert A\rVert}(\lVert B\rVert)+\lVert R\rVert`$。

對 $`X,Y\in T`$，遞歸定義 $`X\lt Y`$。

- 若 $`X=0`$，則 $`X\lt Y\iff Y\ne 0`$。
- 若 $`X\ne 0`$ 且 $`Y=0`$，則 $`X\lt Y`$ 為假。
- 設 $`X=\psi_A(B)+R`$ 且 $`Y=\psi_C(D)+S`$。
  - 若 $`A\ne C`$，則 $`X\lt Y\iff A\lt C`$。
  - 若 $`A=C`$ 且 $`B\ne D`$，則 $`X\lt Y\iff B\lt D`$。
  - 若 $`A=C`$ 且 $`B=D`$，則 $`X\lt Y\iff R\lt S`$。

## 標準形

對 $`U,X\in T`$，遞歸定義分量的集合 $`G_U(X)`$。

- 若 $`X=0`$，則 $`G_U(X)=\varnothing`$。
- 設 $`X=\psi_A(B)+R`$。
  - 若 $`A\lt U`$，則 $`G_U(X)=G_U(R)`$。
  - 若 $`U\leq A`$，則 $`G_U(X)=\{B\}\cup G_U(B)\cup G_U(A)\cup G_U(R)`$。

標準項的集合 $`\mathrm{OT}`$ 定義如下。

- $`0\in\mathrm{OT}`$。
- 主項 $`\psi_A(B)`$ 是標準項當且僅當 $`A,B\in\mathrm{OT}`$ 且 $`\forall Z\in G_A(B),\ Z\lt B`$。
- 主項的和 $`X_1+\cdots+X_m`$ 是標準項當且僅當每個 $`X_i`$ 都是標準項且 $`X_1\geq\cdots\geq X_m`$。

待翻譯的項全體為 $`\mathcal P=\{X\in\mathrm{OT}\mid X\lt \Omega_1\}`$。例如，$`\Omega_1`$ 可在參數中出現，但 $`\Omega_1`$ 本身不屬於 $`\mathcal P`$。

## 基本序列

對 $`X,Y\in T`$，如下定義 $`\mathrm{dom}(X)`$ 和 $`X[Y]`$。
以下簡記 $`d(X)=\mathrm{dom}(X)`$。求和符號表示項序列的拼接。

- 若 $`X=0`$，則 $`d(X)=0`$，$`X[Y]=0`$。
- 若 $`X=Q+R`$、$`Q\in P`$、$`R\ne 0`$，則 $`d(X)=d(R)`$，$`X[Y]=Q+R[Y]`$。
- 設 $`X=\psi_A(B)`$。
  - 設 $`d(B)=0`$。
    - 若 $`d(A)=0`$，則 $`d(X)=X`$，$`X[Y]=0`$。
    - 若 $`d(A)=1`$，則 $`d(X)=X`$，$`X[Y]=Y`$。
    - 若 $`d(A)\notin\{0,1\}`$，則 $`d(X)=d(A)`$，$`X[Y]=\psi_{A[Y]}(0)`$。
  - 若 $`d(B)=1`$，則令 $`d(X)=\omega`$。
    - 若 $`Y=\underline n`$，則 $`X[Y]=\underbrace{\psi_A(B[0])+\cdots+\psi_A(B[0])}_{n\text{ 項}}`$。
    - 否則，$`X[Y]=0`$。
  - 若 $`d(B)=\omega`$，則 $`d(X)=\omega`$，$`X[Y]=\psi_A(B[Y])`$。
  - 設 $`d(B)\notin\{0,1,\omega\}`$。
    - 若 $`d(B)\lt X`$，則 $`d(X)=d(B)`$，$`X[Y]=\psi_A(B[Y])`$。
    - 若 $`X\leq d(B)`$，則令 $`d(X)=\omega`$。將 $`d(B)`$ 的首個主項的下標記為 $`Z`$，並令 $`U=Z[0]`$。
      - 定義 $`W_0=\psi_U(0)`$，$`W_{n+1}=\psi_U(B[W_n])`$。
      - 若 $`Y=\underline n`$，則 $`X[Y]=\psi_A(B[W_n])`$。
      - 否則，$`X[Y]=\psi_A(B[W_0])`$。

將 $`X\in\mathcal P`$ 按自然數 $`n`$ 展開的結果記為 $`X[n]`$。在 $`0`$ 處停止。

- 若 $`d(X)=1`$，則對於任意 $`n`$ 均有 $`X[n]=X[\underline 0]`$。
- 若 $`d(X)=\omega`$，則 $`X[n]=X[\underline n]`$。

例如 $`\omega[n]=\underline n`$，$`(\omega+1)[n]=\omega`$。
