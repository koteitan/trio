[← Back](../README.md) | [Chinese (Simplified)](history-zh-Hans.md) | [Chinese (Traditional)](history-zh-Hant.md) | [English](history.md) | [Japanese](history-ja.md) | [Korean](history-ko.md)

# 三元数列与扩展 Buchholz ψ 函数的对应（定义的差异）

- ← 表示与左邻单元格的定义相同。
- ◀ 表示补充定义了左邻单元格未规定的值或条件。
- ★ 表示仅把该行规则从左邻版本改为本版本，就存在转换结果发生变化的矩阵。

| 内容 | 1. [Ytosk 的 Fandom 文章](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO) | 2. Ytosk 的 Miro 图（未公开） | 3. [hemisemidemipresent 的 JavaScript 版](https://github.com/hemisemidemipresent/bms) | 4. [本文的定义](proof/zh-Hans/translation.md) |
|---|---|---|---|---|
| 定义日期 | 2020/9/6 | 2024/6/3 | [2026/5/19](https://github.com/hemisemidemipresent/bms/commit/3a36161111bd835a7dcfbf8321826a79d939387c) | 2026/12/29 |
| 空矩阵的值 | 未定义 | ◀ $`0`$ | ← | ← |
| 第 $`2`$ 个分量为 $`0`$ 的列的下标 | 正文未定义（示例表中为 $`0`$） | ◀ $`0`$ | ← | ← |
| 末列的升级 | 未定义 | ◀ 不升级 | ← | ← |
| 紧随其后的列和祖先列中都没有升级目标时 | 未定义 | 候选列耗尽后的判定不明确 | ◀ 不升级 | ← |
| 标准化时从 $`\eta'`$ 截去的尾部范围 | 不分解为商和余数 | 令 $`\eta'=\Omega_{\eta+1}\cdot\delta+\delta'`$，但未指定余数 $`\delta'`$ 的上界 | ◀ 截去由小于 $`\Omega_{\eta+1}`$ 的主项连续组成的尾部 | ← |
| 有多个零列 $`(0,0,0)`$ 时矩阵的值 | 首列的值 | ★ 所有零列的值之和 | ← | ← |
| 与候选父列比较的分量相等时 | 不认定为父列 | ★ 认定为父列（按图中不等号） | ★ 不认定为父列 | ← |
| 当父列 $`(a,b,c)`$ 的子列 $`(x,y,z)`$ 是升级目标且自身有子列时，将 $`(x,y,z)`$ 从和中排除的条件 | 其所有子列的第 $`3`$ 个分量都为 $`1`$ | ★ 最后一个子列是 $`(a+1,b,1)`$ | ★ 最后一个子列是 $`(x+1,y,1)`$ | ← |
| 标准化时改写所用的值 | 满足共尾数等条件时使用内层参数 | ★ 使用商 $`\delta`$ | ★ 使用从 $`\eta'`$ 去掉尾部后剩余的部分 | ← |
| 逆映射 $`F`$（从 EBP 到 TSS） | 未定义 | ← | ← | ◀ 对可数标准项 $`X`$，[搜索](proof/zh-Hans/translation.md#从项翻译为三元数列)满足 $`E(M)=X`$ 的标准三元数列 $`M`$ |

# 1. [Ytosk 的 Fandom 文章](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO)

## 定义

对象为从下列矩阵 $`S`$ 经展开得到的小于 $`S`$ 的标准三元数列 $`M`$。

```math
S=(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0).
```

设 $`M=C_0\cdots C_{\ell-1}`$，记 $`C_i=(a_i,b_i,c_i)`$。
将列 $`i`$ 的 $`\psi`$ 下标记为 $`v_i=v(M,i)`$，列值记为 $`o_i=o(M,i)`$。
**整个矩阵的值取首列的值 $`E(M)=o_0`$**。空矩阵的值未指定。

### 父列和子列

按照[原文引用的 BMS 定义](https://googology.fandom.com/wiki/Bashicu_matrix_system#Definition_with_mathematical_equations)，列 $`i`$ 的父列 $`P_r(i)`$ 依行号 $`r=0,1,2`$ 的顺序确定。

- 若 $`r=0`$，按 $`i-1,i-2,\ldots,0`$ 的顺序检查，把首个满足 $`a_j\lt a_i`$ 的列 $`j`$ 记为 $`P_0(i)`$。
- 若 $`r=1`$，按 $`P_0(i),P_0^2(i),\ldots`$ 的顺序检查，把首个满足 $`b_j\lt b_i`$ 的列 $`j`$ 记为 $`P_1(i)`$。
- 若 $`r=2`$，按 $`P_1(i),P_1^2(i),\ldots`$ 的顺序检查，把首个满足 $`c_j\lt c_i`$ 的列 $`j`$ 记为 $`P_2(i)`$。
- 若无这样的列，则该行没有父列。

列 $`i`$ 的子列集合记为 $`D_i=\{j\mid P_0(j)=i\}`$。下文对列求和时按列号从小到大的顺序进行。

### 下标

将列 $`i+1`$ 对其紧前一列 $`i`$ 进行升级的条件简记为 $`A_i`$。

```math
A_i\iff c_i=0\ \land\ c_{i+1}=1\ \land\ b_{i+1}=b_i\space
\land\ \exists m\,\bigl(P_1(i)\lt m\lt i\ \land\ C_m=C_{i+1}\bigr).
```

令 $`v_i`$ 为满足下列所有适用条件的最小序数。

- 当 $`c_i=0`$ 时
  - $`v_i\geq v_{P_1(i)}+1`$。
  - 若 $`A_i`$，则 $`v_i\geq v_{i+1}`$。
  - 取存在满足 $`m=P_0^k(i)`$ 的 $`k\geq 1`$ 且满足 $`c_m=1`$、$`c_{P_0(m)}=0`$、$`b_m=b_i`$ 的最大 $`m`$。若 $`a_{i+1}\gt a_m`$，则 $`v_i\geq v_m`$。
- 当 $`c_i=1`$ 时
  - $`v_i\geq v_{P_2(i)}+\omega`$。
  - 若 $`j\in D_i`$ 且 $`c_j=1`$，则 $`v_i\geq v_j`$。
  - 若 $`p=P_0(i)`$、$`c_p=1`$，则令 $`M_{\lt i}=C_0\cdots C_{i-1}`$、$`\Sigma_i=\sum_{j\in D_i}o_j`$，并有 $`v_i\geq v(M_{\lt i},p)\cdot\omega^{\omega^{\Sigma_i}}`$。

对于 $`c_i=0`$ 的三个条件，正文依次未规定以下情形的处理方法，即没有父列 $`P_1(i)`$、没有下一列、没有符合条件的祖先列。原文的示例表中，满足 $`b_i=0`$ 的列的下标为 $`0`$。

### 列值

从列 $`n`$ 的子列 $`i\in D_n`$ 中排除满足下列任一条件的列，所得集合记为 $`D_n^*`$。

- $`c_n=c_i=1`$。
- $`A_{i-1}`$ 成立，且对所有 $`j\in D_i`$ 均有 $`c_j=1`$。当 $`D_i=\varnothing`$ 时此全称条件也成立。

标准化记为 $`\sigma`$。列值 $`o_n`$ 和原文中标准化前的表达式 $`\mathrm{NSE}(M,n)`$ 分别如下。

```math
\begin{aligned}
o_n&=\sigma\left(\psi_{v_n}\left(\sum_{i\in D_n^*}o_i\right)\right),\cr
\mathrm{NSE}(M,n)&=\psi_{v_n}\left(\sum_{i\in D_n^*}\mathrm{NSE}(M,i)\right).
\end{aligned}
```

### 标准化

令 $`\sigma(0)=0`$。原文为下列两个改写公式列出了以下共同条件。$`\mathrm{cf}`$ 表示共尾数，$`\mathrm{card}`$ 表示基数。

- $`\sigma(\gamma_1)\lt \sigma(\gamma_2)`$。
- 对每个 $`i=1,2`$ 都有 $`\mathrm{cf}(\sigma(\gamma_i))\gt \max\{\Omega_{\sigma(\alpha)},\Omega_{\sigma(\beta)}\}`$。
- $`\mathrm{card}(\sigma(\gamma_3))\lt \Omega_{\beta+1}`$。
- $`\sigma(\gamma_4)\lt \sigma(\gamma_5)`$、$`\mathrm{cf}(\gamma_4)=\Omega_{\gamma_1}`$、$`\mathrm{cf}(\gamma_5)=\Omega_{\gamma_2}`$。

在这些条件下，

```math
\begin{aligned}
\sigma\bigl(\psi_\alpha(\gamma_1+\psi_\beta(\gamma_2)+\gamma_3)\bigr)
&=\sigma\bigl(\psi_\alpha(\sigma(\gamma_2)+\sigma(\gamma_3))\bigr),\cr
\sigma\bigl(\psi_\alpha(\gamma_4+\psi_{\psi_\beta(\gamma_5)}(0)+\gamma_3)\bigr)
&=\sigma\bigl(\psi_{\sigma(\alpha)}(\sigma(\gamma_5)+\sigma(\gamma_3))\bigr).
\end{aligned}
```

两个改写都不适用时，定义如下。

- 若为主项，则 $`\sigma(\psi_\alpha(\gamma))=\psi_{\sigma(\alpha)}(\sigma(\gamma))`$。
- 若为和，则 $`\sigma(\alpha+\beta)=\sigma(\alpha)+\sigma(\beta)`$。

# 2. Ytosk 的 Miro 图（未公开）

## 新增定义

- ◀ **空矩阵**　$`E(\varnothing)=0`$。
- ◀ **第 $`2`$ 个分量为 $`0`$ 的列**　若 $`b_i=0`$，则 $`v_i=0`$。
- ◀ **末列**　将列 $`i`$ 的升级目标记为 $`U(i)`$。若 $`i=\ell-1`$，则令 $`U(i)=-1`$。$`-1`$ 表示无升级目标。

## 定义变更

### ★ 整个矩阵的值

将只取首列的规则改为考虑所有零列。

```math
E(M)=\sigma\left(\sum_{\substack{0\leq i\lt \ell\cr  C_i=(0,0,0)}}o_i\right).
```

### ★ 父列的判定

列 $`i`$ 的第 $`r`$ 行分量记为 $`M_{i,r}`$。候选列的检查顺序与第 $`1`$ 节相同。

- 对于候选列 $`q`$，若 $`M_{q,r}\gt M_{i,r}`$，则检查下一个候选列。
- 若 $`M_{q,r}\leq M_{i,r}`$，则令 $`P_r(i)=q`$。按图中的不等号理解，这也包含分量相等的情形。

### ★ 将升级目标列从和中排除的条件

若 $`b_i=0`$、$`c_i=1`$、$`i=\ell-1`$ 中任一成立，则令 $`U(i)=-1`$。否则令 $`p=P_1(i)`$，$`L=(a_p+1,b_i,c_p+1)`$。

- 若 $`P_1(i+1)=p`$ 且 $`C_{i+1}=L`$，则 $`U(i)=i+1`$。
- 否则，按 $`P_0(i),P_0^2(i),\ldots`$ 的顺序检查，将首个满足 $`P_1(q)=p`$、$`C_q=L`$、$`a_q\lt a_{i+1}`$ 的列 $`q`$ 记为 $`U(i)`$。候选列耗尽后的判定见第 $`3`$ 节。

令 $`B_i=(a_i+1,b_i,1)`$。从列 $`n`$ 的子列 $`i\in D_n`$ 中排除符合下列任一条件的列，所得集合记为 $`D_n^*`$。

- $`C_i=B_n`$。
- 存在 $`k`$ 使得 $`U(k)=i`$，并且下列两条之一成立。
  - $`D_i=\varnothing`$。
  - $`D_i\ne\varnothing`$ 且 $`C_{\max D_i}=B_n`$。比较基准是父列 $`n`$。

### 下标与列值

利用上述 $`U(i)`$ 和 $`D_i^*`$ 如下求出 $`v_i`$ 和 $`o_i`$。

- 若 $`b_i=0`$，则 $`v_i=0`$。
- 当 $`b_i\gt 0`$ 且 $`c_i=0`$ 时
  - 若 $`U(i)=-1`$，则 $`v_i=v_{P_1(i)}+1`$。
  - 若 $`U(i)\geq 0`$，记 $`v_{U(i)}`$ 最后的加法主项为 $`\omega^\alpha`$，则 $`v_i=v_{P_1(i)}+\omega^\alpha`$。
- 若 $`b_i\gt 0`$ 且 $`c_i=1`$，则令 $`\rho=1+\sum_{j\in D_i,\ C_j=B_i}\omega^{\sum_{k\in D_j}o_k}`$，并取 $`v_i=v_{P_1(i)}+\omega^\rho`$。
- 无论哪种情形，均有 $`o_i=\psi_{v_i}\left(\sum_{j\in D_i^*}o_j\right)`$。

### ★ 标准化时改写所用的值

将 $`\psi_\alpha`$ 的参数中已处理的部分记为 $`\beta`$，剩余部分记为 $`\gamma`$，如下定义 $`s(\alpha,\beta,\gamma)`$。

- 若 $`\gamma=0`$，则 $`s(\alpha,\beta,0)=\psi_\alpha(\beta)`$。
- 若 $`\gamma=\psi_\eta(\eta')+\gamma'`$，则分解为 $`\eta'=\Omega_{\eta+1}\cdot\delta+\delta'`$。图中没有注明余数 $`\delta'`$ 的上界。
  - 若 $`\beta\lt \eta'`$ 且 $`\gamma\gt \Omega_\alpha`$，则用商 $`\delta`$ 并令 $`s(\alpha,\beta,\gamma)=s(\alpha,\delta+(\psi_\eta(\eta')-\psi_\eta(\delta)),\gamma')`$。这里 $`-`$ 表示左减法。
  - 否则，$`s(\alpha,\beta,\gamma)=s(\alpha,\beta+\psi_\eta(\eta'),\gamma')`$。

标准化定义如下。

- $`\sigma(0)=0`$。
- $`\sigma(\psi_\beta(\gamma)+R)=s(\sigma(\beta),0,\sigma(\gamma))+\sigma(R)`$。

# 3. [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms)

## 新增定义

### ◀ 找不到升级目标时

若紧随其后的列不满足条件，且祖先列中也无满足条件者，则无升级目标。沿用第 $`2`$ 节的记号，写作 $`U(i)=-1`$。
此时，若 $`b_i\gt 0`$ 且 $`c_i=0`$，则 $`v_i=v_{P_1(i)}+1`$。

### ◀ 标准化时截去的尾部范围

设 $`\eta'=Q_1+\cdots+Q_m`$ 是主项之和。从末尾开始依次截去小于 $`\Omega_{\eta+1}`$ 的主项，直至不再满足此条件。剩余部分记为 $`T`$。

- 若所有 $`Q_j`$ 都小于 $`\Omega_{\eta+1}`$，则 $`T=0`$。空和也属于此情况。
- 否则令 $`k=\max\{j\mid Q_j\geq\Omega_{\eta+1}\}`$，并取 $`T=Q_1+\cdots+Q_k`$。

## 定义变更

### ★ 父列的判定

- 若 $`M_{q,r}\geq M_{i,r}`$，则检查下一个候选列。
- 若 $`M_{q,r}\lt M_{i,r}`$，则令 $`P_r(i)=q`$。

### ★ 将升级目标列从和中排除的条件

若列 $`n`$ 的子列 $`i`$ 是某一列的升级目标，且 $`D_i\ne\varnothing`$，则与最后一个子列比较的基准由父列 $`n`$ 改为列 $`i`$ 本身。

- 第 $`2`$ 节中，若 $`C_{\max D_i}=B_n=(a_n+1,b_n,1)`$ 则排除。
- 第 $`3`$ 节中，若 $`C_{\max D_i}=B_i=(a_i+1,b_i,1)`$ 则排除。

对于 $`C_i=B_n`$ 的情形，以及作为升级目标且满足 $`D_i=\varnothing`$ 的情形，仍予以排除。

### ★ 标准化时改写所用的值

当 $`\gamma=\psi_\eta(\eta')+\gamma'`$、$`\beta\lt \eta'`$、$`\gamma\gt \Omega_\alpha`$ 时，将第 $`2`$ 节的商 $`\delta`$ 替换为上述 $`T`$。

```math
s(\alpha,\beta,\gamma)
=s\bigl(\alpha,T\oplus(\psi_\eta(\eta')\ominus\psi_\eta(T)),\gamma'\bigr).
```

$`\oplus`$ 和 $`\ominus`$ 遵循[项的运算](proof/zh-Hans/translation.md#项的运算)。

# 4. koteitan/trio

## 新增定义

### 从 TSS 到 EBP 的转换映射

根据第 $`3`$ 节的求值规则，定义将小于 SRO 的标准三元数列 $`M\in\mathcal M`$ 转换为扩展 Buchholz $`\psi`$ 函数的可数标准项 $`E(M)\in\mathcal P`$ 的映射。

```math
E\colon\mathcal M\longrightarrow\mathcal P,\qquad
M\longmapsto\Sigma(o_i\mid 0\leq i\lt \ell,\ C_i=(0,0,0)).
```

根据[从 TSS 到 EBP 的转换映射的定义](proof/zh-Hans/translation.md#列的下标与值)，将零列的值 $`o_i`$ 按列号递增的顺序，用[每一步都标准化的求和运算](proof/zh-Hans/translation.md#标准化) $`\Sigma`$ 相加。

## 定义变更

### 标准化的时机

在第 $`3`$ 节中，将所有零列的值相加后只进行一次标准化。本文则在计算的每一步都应用同一个标准化运算 $`\sigma`$。

- 若求下标 $`v_i`$ 的公式右边为 $`V`$，则令 $`v_i=\sigma(V)`$。
- 从左向右求和，每加一项都进行标准化。令 $`\Sigma()=0`$，$`\Sigma(X_1,\ldots,X_m,X)=\sigma(\Sigma(X_1,\ldots,X_m)\oplus X)`$。
- 列值取 $`o_i=\sigma\bigl(\psi_{v_i}(\Sigma(o_j\mid j\in D_i^*))\bigr)`$。
- 整个矩阵的值也用相同的求和运算，即 $`E(M)=\Sigma(o_i\mid C_i=(0,0,0))`$。

### 非标准矩阵产生不同结果的例子

以下矩阵不在[标准三元数列](proof/zh-Hans/tss.md#标准三元数列)的范围内。应用两种求值规则会得到不同的结果。

```math
M=(0,0,0)(1,0,0)(2,0,0)(3,1,0)(1,0,0)(2,1,0).
```

令 $`A=\psi_0(\Omega_1)=\varepsilon_0`$，$`B=\psi_0(A)`$。差异出现在将首列的两个子列的值相加时。

- **第 $`3`$ 节**　按标准化前的项的序有 $`B\lt A`$，故 $`B\oplus A=A`$。最终值为 $`\sigma(\psi_0(A))=A=\varepsilon_0`$。
- **本文**　由于加法前已有 $`\sigma(B)=A`$，和中保留 $`A+A`$。最终值为 $`\sigma(\psi_0(A+A))=\psi_0(\Omega_1+\varepsilon_0)`$。

### 标准矩阵的比较

对小于 SRO 的标准三元数列，尚未发现第 $`3`$ 节与本文的定义给出不同最终值的例子。计入下标中的出现次数，在 $`\psi`$ 至多出现 $`9`$ 次的可数标准项所对应的 $`15{,}891`$ 个矩阵上，最终值全部一致。
