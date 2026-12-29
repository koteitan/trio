[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/translation.md) | [Chinese (Traditional)](../zh-Hant/translation.md) | [English](../en/translation.md) | [Japanese](../ja/translation.md) | [Korean](../ko/translation.md)

# 翻译映射的定义

[概述](../../README-zh-Hans.md) · [扩展 Buchholz ψ 函数](psi.md) · [三元数列系统](tss.md) · [主定理一览](../../README-zh-Hans.md#主定理)

先定义从矩阵求出项的求值映射 $`E`$，再定义求出其值为指定项的矩阵的翻译映射 $`F`$。
从矩阵到项的求值基于 [Ytosk 的方法](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO)，在每一步都将项标准化。下列公式与原文最小性条件在一般情形下的等价性尚未证明。

## 项的运算

区分主项序列的拼接与对应于序数加法的运算。后者记为 $`X\oplus Y`$，它与辅助运算 $`X\ominus Y`$ 一同定义如下。

- 若 $`X=0`$，则 $`X\oplus Y=Y`$，$`X\ominus Y=0`$。
- 若 $`Y=0`$，则 $`X\oplus Y=X`$，$`X\ominus Y=X`$。
- 设 $`X=Q+R`$，$`Y=Q'+R'`$，$`Q,Q'\in P`$。
  - 若 $`Q\lt Q'`$，则 $`X\oplus Y=Y`$。否则，$`X\oplus Y=Q+(R\oplus Y)`$。
  - 若 $`Q\gt Q'`$，则 $`X\ominus Y=X`$。否则，$`X\ominus Y=R\ominus R'`$。

截取首部或尾部的运算 $`H_U,K_U,L`$ 定义如下。

- 若 $`X=0`$，则 $`H_U(X)=K_U(X)=L(X)=0`$。
- 设 $`X=Q+R`$，$`Q\in P`$。
  - 若 $`Q\lt \Omega_U`$，则 $`H_U(X)=0`$。否则，$`H_U(X)=Q+H_U(R)`$。
  - 若 $`K_U(R)=0`$ 且 $`Q\lt \Omega_U`$，则 $`K_U(X)=0`$。否则，$`K_U(X)=Q+K_U(R)`$。
  - 若 $`R=0`$，则 $`L(X)=Q`$。否则，$`L(X)=L(R)`$。

表示 $`\omega`$ 的幂的项 $`W(X)`$ 定义如下。

- 若 $`X\lt \psi_0(\Omega_1)`$，则 $`W(X)=\psi_0(X)`$。
- 否则，令 $`X=\psi_A(B)+R`$，$`D=H_{A\oplus 1}(B)`$，则 $`W(X)=\psi_A(D\oplus(X\ominus\psi_A(D)))`$。

## 标准化

从左向右构造 $`\psi_A`$ 的参数。已处理部分记为 $`B`$，剩余部分记为 $`X`$，如下定义 $`J_A(B,X)`$。

- 若 $`X=0`$，则 $`J_A(B,X)=\psi_A(B)`$。
- 设 $`X=\psi_U(V)+R`$。
  - 若 $`B\lt V`$ 且 $`\Omega_A\lt X`$，则令 $`D=K_{U\oplus 1}(V)`$，并取 $`J_A(B,X)=J_A(D\oplus(\psi_U(V)\ominus\psi_U(D)),R)`$。
  - 否则，$`J_A(B,X)=J_A(B\oplus\psi_U(V),R)`$。

递归定义标准化 $`\sigma`$。

- $`\sigma(0)=0`$。
- 若 $`X=\psi_A(B)+R`$，则 $`\sigma(X)=J_{\sigma(A)}(0,\sigma(B))\oplus\sigma(R)`$。

有限序列的和 $`\Sigma(X_1,\ldots,X_m)`$ 从左到右依次标准化。

- $`\Sigma()=0`$。
- $`\Sigma(X_1,\ldots,X_m,X)=\sigma(\Sigma(X_1,\ldots,X_m)\oplus X)`$。

按列号求 $`\Sigma`$ 时，从小到大依次计算。下文中被排除在求和范围外的列以 $`0`$ 代入，执行相同的步骤。

## 列的下标与值

记列 $`i`$ 的子列集合为 $`D_i=\{j\mid P_0(j)=i\}`$，特殊形式的列为 $`B_i=(a_{0i}+1,a_{1i},1)`$。

将提升下标的列 $`U(i)`$ 定义如下。

- 若 $`a_{1i}=0`$、$`a_{2i}=1`$、$`i+1=\ell`$、$`P_1(i)=\bot`$ 中任一成立，则 $`U(i)=\bot`$。
- 否则，令 $`p=P_1(i)`$，$`C=(a_{0p}+1,a_{1i},a_{2p}+1)`$。
  - 若 $`P_1(i+1)=p`$ 且 $`C_{i+1}=C`$，则 $`U(i)=i+1`$。
  - 否则，按 $`P_0(i),P_0^2(i),\ldots`$ 的顺序检查，将首个同时满足 $`P_1(j)=p`$、$`C_j=C`$、$`a_{0j}\lt a_{0,i+1}`$ 的 $`j`$ 记为 $`U(i)`$。
  - 若不存在这样的 $`j`$，则 $`U(i)=\bot`$。

从子列 $`j\in D_i`$ 中排除符合下述任一条件的列，所得集合记为 $`D_i^*`$。

- $`C_j=B_i`$。
- 存在 $`k`$ 使 $`U(k)=j`$，且下列两条之一成立。
  - $`D_j=\varnothing`$。
  - $`D_j\ne\varnothing`$ 且 $`C_{\max D_j}=B_j`$。

同时定义列 $`i`$ 的下标 $`v_i`$ 和值 $`o_i`$。令 $`v_\bot=0`$。

- 若 $`a_{1i}=0`$，则 $`v_i=0`$。
- 设 $`a_{1i}\gt 0`$ 且 $`a_{2i}=0`$。
  - 若 $`U(i)=\bot`$，则 $`v_i=\sigma(v_{P_1(i)}\oplus 1)`$。
  - 若 $`U(i)\ne\bot`$，则 $`v_i=\sigma(v_{P_1(i)}\oplus L(v_{U(i)}))`$。
- 设 $`a_{1i}\gt 0`$ 且 $`a_{2i}\gt 0`$。
  - 将 $`D_i`$ 的全部子列排列为 $`j_1\lt \cdots\lt j_m`$。对每个 $`j\in D_i`$ 如下定义。
    - 若 $`C_j=B_i`$，则 $`T_j=W(\Sigma(o_k\mid k\in D_j))`$。
    - 若 $`C_j\ne B_i`$，则 $`T_j=0`$。
  - $`v_i=\sigma(v_{P_1(i)}\oplus W(\Sigma(1,T_{j_1},\ldots,T_{j_m})))`$。
- 无论哪种情形，均有 $`o_i=\sigma(\psi_{v_i}(\Sigma(o_j\mid j\in D_i^*)))`$。

分别给 $`v_i,o_i`$ 分配自然数编号 $`h(v_i),h(o_i)`$，要求右边各值的编号严格小于左边的编号。例如有 $`h(v_i)\lt h(o_i)`$，且若 $`j\in D_i^*`$ 则 $`h(o_j)\lt h(o_i)`$。
此条件可避免计算时出现循环依赖。整个矩阵的值是各零列的值之和。

```math
E(M)=\Sigma(o_i\mid 0\leq i\lt \ell,\ C_i=(0,0,0)).
```

例如，对 $`M=(0,0,0)(1,1,1)`$ 有 $`v_1=W(1)=\omega`$，$`o_1=\psi_\omega(0)=\Omega_\omega`$。
由于 $`v_0=0`$ 且 $`D_0^*=\{1\}`$，得 $`E(M)=o_0=\psi_0(\Omega_\omega)`$。
而在 $`M=(0,0,0)(0,0,0)`$ 中有两个零列，故 $`E(M)=1+1=2`$。

## 从项翻译为三元数列

固定 $`X\in\mathcal P`$。将从 $`M\in\mathcal S`$ 出发且限制深度和复制次数的搜索记为 $`F_k(X,M)`$。
$`\bot`$ 表示在这一上限内未找到。

- 若 $`k=0`$，则 $`F_0(X,M)=\bot`$。
- 设 $`k\gt 0`$。
  - 若 $`M\ne S`$ 且 $`E(M)=X`$，则 $`F_k(X,M)=M`$。
  - 否则令 $`I=\{i\in\mathbb N\mid i\lt k,\ X\leq E(M[i])\}`$。
    - 若 $`I=\varnothing`$，则 $`F_k(X,M)=\bot`$。
    - 若 $`I\ne\varnothing`$，则 $`F_k(X,M)=F_{k-1}(X,M[\min I])`$。

对空矩阵，搜索时约定 $`\varnothing[i]=\varnothing`$。这不算一步展开。
将上限依次增至 $`1,2,\ldots`$，返回首次成功时的矩阵。

```math
k_X=\min\{k\geq 1\mid F_k(X,S)\ne\bot\},\qquad F(X)=F_{k_X}(X,S).
```

由[搜索的终止性](graph.md)，对每个 $`X\in\mathcal P`$ 都存在 $`k_X`$。

例如，对 $`X=0`$，先检查 $`S[0]=(0,0,0)`$，其值为 $`1`$。接着 $`(0,0,0)[0]=\varnothing`$ 的值为 $`0`$。
上限也计入最后的相等性检查，故 $`F_1(0,S)=F_2(0,S)=\bot`$，$`F_3(0,S)=\varnothing`$。
