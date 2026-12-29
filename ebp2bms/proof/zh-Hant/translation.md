[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/translation.md) | [Chinese (Traditional)](../zh-Hant/translation.md) | [English](../en/translation.md) | [Japanese](../ja/translation.md) | [Korean](../ko/translation.md)

# 翻譯映射的定義

[概述](../../README-zh-Hant.md) · [擴展 Buchholz ψ 函數](psi.md) · [三元數列系統](tss.md) · [主定理一覽](../../README-zh-Hant.md#主定理)

先定義從矩陣求出項的求值映射 $`E`$，再定義求出其值為指定項的矩陣的翻譯映射 $`F`$。
從矩陣到項的求值基於 [Ytosk 的方法](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO)，在每一步都將項標準化。下列公式與原文最小性條件在一般情形下的等價性尚未證明。

## 項的運算

區分主項序列的拼接與對應於序數加法的運算。後者記為 $`X\oplus Y`$，它與輔助運算 $`X\ominus Y`$ 一同定義如下。

- 若 $`X=0`$，則 $`X\oplus Y=Y`$，$`X\ominus Y=0`$。
- 若 $`Y=0`$，則 $`X\oplus Y=X`$，$`X\ominus Y=X`$。
- 設 $`X=Q+R`$，$`Y=Q'+R'`$，$`Q,Q'\in P`$。
  - 若 $`Q\lt Q'`$，則 $`X\oplus Y=Y`$。否則，$`X\oplus Y=Q+(R\oplus Y)`$。
  - 若 $`Q\gt Q'`$，則 $`X\ominus Y=X`$。否則，$`X\ominus Y=R\ominus R'`$。

截取首部或尾部的運算 $`H_U,K_U,L`$ 定義如下。

- 若 $`X=0`$，則 $`H_U(X)=K_U(X)=L(X)=0`$。
- 設 $`X=Q+R`$，$`Q\in P`$。
  - 若 $`Q\lt \Omega_U`$，則 $`H_U(X)=0`$。否則，$`H_U(X)=Q+H_U(R)`$。
  - 若 $`K_U(R)=0`$ 且 $`Q\lt \Omega_U`$，則 $`K_U(X)=0`$。否則，$`K_U(X)=Q+K_U(R)`$。
  - 若 $`R=0`$，則 $`L(X)=Q`$。否則，$`L(X)=L(R)`$。

表示 $`\omega`$ 的冪的項 $`W(X)`$ 定義如下。

- 若 $`X\lt \psi_0(\Omega_1)`$，則 $`W(X)=\psi_0(X)`$。
- 否則，令 $`X=\psi_A(B)+R`$，$`D=H_{A\oplus 1}(B)`$，則 $`W(X)=\psi_A(D\oplus(X\ominus\psi_A(D)))`$。

## 標準化

從左向右構造 $`\psi_A`$ 的參數。已處理部分記為 $`B`$，剩餘部分記為 $`X`$，如下定義 $`J_A(B,X)`$。

- 若 $`X=0`$，則 $`J_A(B,X)=\psi_A(B)`$。
- 設 $`X=\psi_U(V)+R`$。
  - 若 $`B\lt V`$ 且 $`\Omega_A\lt X`$，則令 $`D=K_{U\oplus 1}(V)`$，並取 $`J_A(B,X)=J_A(D\oplus(\psi_U(V)\ominus\psi_U(D)),R)`$。
  - 否則，$`J_A(B,X)=J_A(B\oplus\psi_U(V),R)`$。

遞歸定義標準化 $`\sigma`$。

- $`\sigma(0)=0`$。
- 若 $`X=\psi_A(B)+R`$，則 $`\sigma(X)=J_{\sigma(A)}(0,\sigma(B))\oplus\sigma(R)`$。

有限序列的和 $`\Sigma(X_1,\ldots,X_m)`$ 從左到右依次標準化。

- $`\Sigma()=0`$。
- $`\Sigma(X_1,\ldots,X_m,X)=\sigma(\Sigma(X_1,\ldots,X_m)\oplus X)`$。

按列號求 $`\Sigma`$ 時，從小到大依次計算。下文中被排除在求和範圍外的列以 $`0`$ 代入，執行相同的步驟。

## 列的下標與值

記列 $`i`$ 的子列集合為 $`D_i=\{j\mid P_0(j)=i\}`$，特殊形式的列為 $`B_i=(a_{0i}+1,a_{1i},1)`$。

將提升下標的列 $`U(i)`$ 定義如下。

- 若 $`a_{1i}=0`$、$`a_{2i}=1`$、$`i+1=\ell`$、$`P_1(i)=\bot`$ 中任一成立，則 $`U(i)=\bot`$。
- 否則，令 $`p=P_1(i)`$，$`C=(a_{0p}+1,a_{1i},a_{2p}+1)`$。
  - 若 $`P_1(i+1)=p`$ 且 $`C_{i+1}=C`$，則 $`U(i)=i+1`$。
  - 否則，按 $`P_0(i),P_0^2(i),\ldots`$ 的順序檢查，將首個同時滿足 $`P_1(j)=p`$、$`C_j=C`$、$`a_{0j}\lt a_{0,i+1}`$ 的 $`j`$ 記為 $`U(i)`$。
  - 若不存在這樣的 $`j`$，則 $`U(i)=\bot`$。

從子列 $`j\in D_i`$ 中排除符合下述任一條件的列，所得集合記為 $`D_i^*`$。

- $`C_j=B_i`$。
- 存在 $`k`$ 使 $`U(k)=j`$，且下列兩條之一成立。
  - $`D_j=\varnothing`$。
  - $`D_j\ne\varnothing`$ 且 $`C_{\max D_j}=B_j`$。

同時定義列 $`i`$ 的下標 $`v_i`$ 和值 $`o_i`$。令 $`v_\bot=0`$。

- 若 $`a_{1i}=0`$，則 $`v_i=0`$。
- 設 $`a_{1i}\gt 0`$ 且 $`a_{2i}=0`$。
  - 若 $`U(i)=\bot`$，則 $`v_i=\sigma(v_{P_1(i)}\oplus 1)`$。
  - 若 $`U(i)\ne\bot`$，則 $`v_i=\sigma(v_{P_1(i)}\oplus L(v_{U(i)}))`$。
- 設 $`a_{1i}\gt 0`$ 且 $`a_{2i}\gt 0`$。
  - 將 $`D_i`$ 的全部子列排列為 $`j_1\lt \cdots\lt j_m`$。對每個 $`j\in D_i`$ 如下定義。
    - 若 $`C_j=B_i`$，則 $`T_j=W(\Sigma(o_k\mid k\in D_j))`$。
    - 若 $`C_j\ne B_i`$，則 $`T_j=0`$。
  - $`v_i=\sigma(v_{P_1(i)}\oplus W(\Sigma(1,T_{j_1},\ldots,T_{j_m})))`$。
- 無論哪種情形，均有 $`o_i=\sigma(\psi_{v_i}(\Sigma(o_j\mid j\in D_i^*)))`$。

分別給 $`v_i,o_i`$ 分配自然數編號 $`h(v_i),h(o_i)`$，要求右邊各值的編號嚴格小於左邊的編號。例如有 $`h(v_i)\lt h(o_i)`$，且若 $`j\in D_i^*`$ 則 $`h(o_j)\lt h(o_i)`$。
此條件可避免計算時出現循環依賴。整個矩陣的值是各零列的值之和。

```math
E(M)=\Sigma(o_i\mid 0\leq i\lt \ell,\ C_i=(0,0,0)).
```

例如，對 $`M=(0,0,0)(1,1,1)`$ 有 $`v_1=W(1)=\omega`$，$`o_1=\psi_\omega(0)=\Omega_\omega`$。
由於 $`v_0=0`$ 且 $`D_0^*=\{1\}`$，得 $`E(M)=o_0=\psi_0(\Omega_\omega)`$。
而在 $`M=(0,0,0)(0,0,0)`$ 中有兩個零列，故 $`E(M)=1+1=2`$。

## 從項翻譯為三元數列

固定 $`X\in\mathcal P`$。將從 $`M\in\mathcal S`$ 出發且限制深度和複製次數的搜索記為 $`F_k(X,M)`$。
$`\bot`$ 表示在這一上限內未找到。

- 若 $`k=0`$，則 $`F_0(X,M)=\bot`$。
- 設 $`k\gt 0`$。
  - 若 $`M\ne S`$ 且 $`E(M)=X`$，則 $`F_k(X,M)=M`$。
  - 否則令 $`I=\{i\in\mathbb N\mid i\lt k,\ X\leq E(M[i])\}`$。
    - 若 $`I=\varnothing`$，則 $`F_k(X,M)=\bot`$。
    - 若 $`I\ne\varnothing`$，則 $`F_k(X,M)=F_{k-1}(X,M[\min I])`$。

對空矩陣，搜索時約定 $`\varnothing[i]=\varnothing`$。這不算一步展開。
將上限依次增至 $`1,2,\ldots`$，返回首次成功時的矩陣。

```math
k_X=\min\{k\geq 1\mid F_k(X,S)\ne\bot\},\qquad F(X)=F_{k_X}(X,S).
```

由[搜索的終止性](graph.md)，對每個 $`X\in\mathcal P`$ 都存在 $`k_X`$。

例如，對 $`X=0`$，先檢查 $`S[0]=(0,0,0)`$，其值為 $`1`$。接著 $`(0,0,0)[0]=\varnothing`$ 的值為 $`0`$。
上限也計入最後的相等性檢查，故 $`F_1(0,S)=F_2(0,S)=\bot`$，$`F_3(0,S)=\varnothing`$。
