[← Back](../README.md) | [Chinese (Simplified)](history-zh-Hans.md) | [Chinese (Traditional)](history-zh-Hant.md) | [English](history.md) | [Japanese](history-ja.md) | [Korean](history-ko.md)

# 三元數列與擴展 Buchholz ψ 函數的對應（定義的差異）

- ← 表示與左鄰單元格的定義相同。
- ◀ 表示補充定義了左鄰單元格未規定的值或條件。
- ★ 表示僅把該行規則從左鄰版本改為本版本，就存在轉換結果發生變化的矩陣。

| 內容 | 1. [Ytosk 的 Fandom 文章](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO) | 2. Ytosk 的 Miro 圖（未公開） | 3. [hemisemidemipresent 的 JavaScript 版](https://github.com/hemisemidemipresent/bms) | 4. [本文的定義](proof/zh-Hant/translation.md) |
|---|---|---|---|---|
| 定義日期 | 2020/9/6 | 2024/6/3 | [2026/5/19](https://github.com/hemisemidemipresent/bms/commit/3a36161111bd835a7dcfbf8321826a79d939387c) | 2026/12/29 |
| 空矩陣的值 | 未定義 | ◀ $`0`$ | ← | ← |
| 第 $`2`$ 個分量為 $`0`$ 的列的下標 | 正文未定義（示例表中為 $`0`$） | ◀ $`0`$ | ← | ← |
| 末列的升級 | 未定義 | ◀ 不升級 | ← | ← |
| 緊隨其後的列和祖先列中都沒有升級目標時 | 未定義 | 候選列耗盡後的判定不明確 | ◀ 不升級 | ← |
| 標準化時從 $`\eta'`$ 截去的尾部範圍 | 不分解為商和余數 | 令 $`\eta'=\Omega_{\eta+1}\cdot\delta+\delta'`$，但未指定余數 $`\delta'`$ 的上界 | ◀ 截去由小於 $`\Omega_{\eta+1}`$ 的主項連續組成的尾部 | ← |
| 有多個零列 $`(0,0,0)`$ 時矩陣的值 | 首列的值 | ★ 所有零列的值之和 | ← | ← |
| 與候選父列比較的分量相等時 | 不認定為父列 | ★ 認定為父列（按圖中不等號） | ★ 不認定為父列 | ← |
| 當父列 $`(a,b,c)`$ 的子列 $`(x,y,z)`$ 是升級目標且自身有子列時，將 $`(x,y,z)`$ 從和中排除的條件 | 其所有子列的第 $`3`$ 個分量都為 $`1`$ | ★ 最後一個子列是 $`(a+1,b,1)`$ | ★ 最後一個子列是 $`(x+1,y,1)`$ | ← |
| 標準化時改寫所用的值 | 滿足共尾數等條件時使用內層參數 | ★ 使用商 $`\delta`$ | ★ 使用從 $`\eta'`$ 去掉尾部後剩餘的部分 | ← |
| 逆映射 $`F`$（從 EBP 到 TSS） | 未定義 | ← | ← | ◀ 對可數標準項 $`X`$，[搜索](proof/zh-Hant/translation.md#從項翻譯為三元數列)滿足 $`E(M)=X`$ 的標準三元數列 $`M`$ |

# 1. [Ytosk 的 Fandom 文章](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO)

## 定義

對象為從下列矩陣 $`S`$ 經展開得到的小於 $`S`$ 的標準三元數列 $`M`$。

```math
S=(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0).
```

設 $`M=C_0\cdots C_{\ell-1}`$，記 $`C_i=(a_i,b_i,c_i)`$。
將列 $`i`$ 的 $`\psi`$ 下標記為 $`v_i=v(M,i)`$，列值記為 $`o_i=o(M,i)`$。
**整個矩陣的值取首列的值 $`E(M)=o_0`$**。空矩陣的值未指定。

### 父列和子列

按照[原文引用的 BMS 定義](https://googology.fandom.com/wiki/Bashicu_matrix_system#Definition_with_mathematical_equations)，列 $`i`$ 的父列 $`P_r(i)`$ 依行號 $`r=0,1,2`$ 的順序確定。

- 若 $`r=0`$，按 $`i-1,i-2,\ldots,0`$ 的順序檢查，把首個滿足 $`a_j\lt a_i`$ 的列 $`j`$ 記為 $`P_0(i)`$。
- 若 $`r=1`$，按 $`P_0(i),P_0^2(i),\ldots`$ 的順序檢查，把首個滿足 $`b_j\lt b_i`$ 的列 $`j`$ 記為 $`P_1(i)`$。
- 若 $`r=2`$，按 $`P_1(i),P_1^2(i),\ldots`$ 的順序檢查，把首個滿足 $`c_j\lt c_i`$ 的列 $`j`$ 記為 $`P_2(i)`$。
- 若無這樣的列，則該行沒有父列。

列 $`i`$ 的子列集合記為 $`D_i=\{j\mid P_0(j)=i\}`$。下文對列求和時按列號從小到大的順序進行。

### 下標

將列 $`i+1`$ 對其緊前一列 $`i`$ 進行升級的條件簡記為 $`A_i`$。

```math
A_i\iff c_i=0\ \land\ c_{i+1}=1\ \land\ b_{i+1}=b_i\space
\land\ \exists m\,\bigl(P_1(i)\lt m\lt i\ \land\ C_m=C_{i+1}\bigr).
```

令 $`v_i`$ 為滿足下列所有適用條件的最小序數。

- 當 $`c_i=0`$ 時
  - $`v_i\geq v_{P_1(i)}+1`$。
  - 若 $`A_i`$，則 $`v_i\geq v_{i+1}`$。
  - 取存在滿足 $`m=P_0^k(i)`$ 的 $`k\geq 1`$ 且滿足 $`c_m=1`$、$`c_{P_0(m)}=0`$、$`b_m=b_i`$ 的最大 $`m`$。若 $`a_{i+1}\gt a_m`$，則 $`v_i\geq v_m`$。
- 當 $`c_i=1`$ 時
  - $`v_i\geq v_{P_2(i)}+\omega`$。
  - 若 $`j\in D_i`$ 且 $`c_j=1`$，則 $`v_i\geq v_j`$。
  - 若 $`p=P_0(i)`$、$`c_p=1`$，則令 $`M_{\lt i}=C_0\cdots C_{i-1}`$、$`\Sigma_i=\sum_{j\in D_i}o_j`$，並有 $`v_i\geq v(M_{\lt i},p)\cdot\omega^{\omega^{\Sigma_i}}`$。

對於 $`c_i=0`$ 的三個條件，正文依次未規定以下情形的處理方法，即沒有父列 $`P_1(i)`$、沒有下一列、沒有符合條件的祖先列。原文的示例表中，滿足 $`b_i=0`$ 的列的下標為 $`0`$。

### 列值

從列 $`n`$ 的子列 $`i\in D_n`$ 中排除滿足下列任一條件的列，所得集合記為 $`D_n^*`$。

- $`c_n=c_i=1`$。
- $`A_{i-1}`$ 成立，且對所有 $`j\in D_i`$ 均有 $`c_j=1`$。當 $`D_i=\varnothing`$ 時此全稱條件也成立。

標準化記為 $`\sigma`$。列值 $`o_n`$ 和原文中標準化前的表達式 $`\mathrm{NSE}(M,n)`$ 分別如下。

```math
\begin{aligned}
o_n&=\sigma\left(\psi_{v_n}\left(\sum_{i\in D_n^*}o_i\right)\right),\cr
\mathrm{NSE}(M,n)&=\psi_{v_n}\left(\sum_{i\in D_n^*}\mathrm{NSE}(M,i)\right).
\end{aligned}
```

### 標準化

令 $`\sigma(0)=0`$。原文為下列兩個改寫公式列出了以下共同條件。$`\mathrm{cf}`$ 表示共尾數，$`\mathrm{card}`$ 表示基數。

- $`\sigma(\gamma_1)\lt \sigma(\gamma_2)`$。
- 對每個 $`i=1,2`$ 都有 $`\mathrm{cf}(\sigma(\gamma_i))\gt \max\{\Omega_{\sigma(\alpha)},\Omega_{\sigma(\beta)}\}`$。
- $`\mathrm{card}(\sigma(\gamma_3))\lt \Omega_{\beta+1}`$。
- $`\sigma(\gamma_4)\lt \sigma(\gamma_5)`$、$`\mathrm{cf}(\gamma_4)=\Omega_{\gamma_1}`$、$`\mathrm{cf}(\gamma_5)=\Omega_{\gamma_2}`$。

在這些條件下，

```math
\begin{aligned}
\sigma\bigl(\psi_\alpha(\gamma_1+\psi_\beta(\gamma_2)+\gamma_3)\bigr)
&=\sigma\bigl(\psi_\alpha(\sigma(\gamma_2)+\sigma(\gamma_3))\bigr),\cr
\sigma\bigl(\psi_\alpha(\gamma_4+\psi_{\psi_\beta(\gamma_5)}(0)+\gamma_3)\bigr)
&=\sigma\bigl(\psi_{\sigma(\alpha)}(\sigma(\gamma_5)+\sigma(\gamma_3))\bigr).
\end{aligned}
```

兩個改寫都不適用時，定義如下。

- 若為主項，則 $`\sigma(\psi_\alpha(\gamma))=\psi_{\sigma(\alpha)}(\sigma(\gamma))`$。
- 若為和，則 $`\sigma(\alpha+\beta)=\sigma(\alpha)+\sigma(\beta)`$。

# 2. Ytosk 的 Miro 圖（未公開）

## 新增定義

- ◀ **空矩陣**　$`E(\varnothing)=0`$。
- ◀ **第 $`2`$ 個分量為 $`0`$ 的列**　若 $`b_i=0`$，則 $`v_i=0`$。
- ◀ **末列**　將列 $`i`$ 的升級目標記為 $`U(i)`$。若 $`i=\ell-1`$，則令 $`U(i)=-1`$。$`-1`$ 表示無升級目標。

## 定義變更

### ★ 整個矩陣的值

將只取首列的規則改為考慮所有零列。

```math
E(M)=\sigma\left(\sum_{\substack{0\leq i\lt \ell\cr  C_i=(0,0,0)}}o_i\right).
```

### ★ 父列的判定

列 $`i`$ 的第 $`r`$ 行分量記為 $`M_{i,r}`$。候選列的檢查順序與第 $`1`$ 節相同。

- 對於候選列 $`q`$，若 $`M_{q,r}\gt M_{i,r}`$，則檢查下一個候選列。
- 若 $`M_{q,r}\leq M_{i,r}`$，則令 $`P_r(i)=q`$。按圖中的不等號理解，這也包含分量相等的情形。

### ★ 將升級目標列從和中排除的條件

若 $`b_i=0`$、$`c_i=1`$、$`i=\ell-1`$ 中任一成立，則令 $`U(i)=-1`$。否則令 $`p=P_1(i)`$，$`L=(a_p+1,b_i,c_p+1)`$。

- 若 $`P_1(i+1)=p`$ 且 $`C_{i+1}=L`$，則 $`U(i)=i+1`$。
- 否則，按 $`P_0(i),P_0^2(i),\ldots`$ 的順序檢查，將首個滿足 $`P_1(q)=p`$、$`C_q=L`$、$`a_q\lt a_{i+1}`$ 的列 $`q`$ 記為 $`U(i)`$。候選列耗盡後的判定見第 $`3`$ 節。

令 $`B_i=(a_i+1,b_i,1)`$。從列 $`n`$ 的子列 $`i\in D_n`$ 中排除符合下列任一條件的列，所得集合記為 $`D_n^*`$。

- $`C_i=B_n`$。
- 存在 $`k`$ 使得 $`U(k)=i`$，並且下列兩條之一成立。
  - $`D_i=\varnothing`$。
  - $`D_i\ne\varnothing`$ 且 $`C_{\max D_i}=B_n`$。比較基準是父列 $`n`$。

### 下標與列值

利用上述 $`U(i)`$ 和 $`D_i^*`$ 如下求出 $`v_i`$ 和 $`o_i`$。

- 若 $`b_i=0`$，則 $`v_i=0`$。
- 當 $`b_i\gt 0`$ 且 $`c_i=0`$ 時
  - 若 $`U(i)=-1`$，則 $`v_i=v_{P_1(i)}+1`$。
  - 若 $`U(i)\geq 0`$，記 $`v_{U(i)}`$ 最後的加法主項為 $`\omega^\alpha`$，則 $`v_i=v_{P_1(i)}+\omega^\alpha`$。
- 若 $`b_i\gt 0`$ 且 $`c_i=1`$，則令 $`\rho=1+\sum_{j\in D_i,\ C_j=B_i}\omega^{\sum_{k\in D_j}o_k}`$，並取 $`v_i=v_{P_1(i)}+\omega^\rho`$。
- 無論哪種情形，均有 $`o_i=\psi_{v_i}\left(\sum_{j\in D_i^*}o_j\right)`$。

### ★ 標準化時改寫所用的值

將 $`\psi_\alpha`$ 的參數中已處理的部分記為 $`\beta`$，剩餘部分記為 $`\gamma`$，如下定義 $`s(\alpha,\beta,\gamma)`$。

- 若 $`\gamma=0`$，則 $`s(\alpha,\beta,0)=\psi_\alpha(\beta)`$。
- 若 $`\gamma=\psi_\eta(\eta')+\gamma'`$，則分解為 $`\eta'=\Omega_{\eta+1}\cdot\delta+\delta'`$。圖中沒有注明余數 $`\delta'`$ 的上界。
  - 若 $`\beta\lt \eta'`$ 且 $`\gamma\gt \Omega_\alpha`$，則用商 $`\delta`$ 並令 $`s(\alpha,\beta,\gamma)=s(\alpha,\delta+(\psi_\eta(\eta')-\psi_\eta(\delta)),\gamma')`$。這裡 $`-`$ 表示左減法。
  - 否則，$`s(\alpha,\beta,\gamma)=s(\alpha,\beta+\psi_\eta(\eta'),\gamma')`$。

標準化定義如下。

- $`\sigma(0)=0`$。
- $`\sigma(\psi_\beta(\gamma)+R)=s(\sigma(\beta),0,\sigma(\gamma))+\sigma(R)`$。

# 3. [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms)

## 新增定義

### ◀ 找不到升級目標時

若緊隨其後的列不滿足條件，且祖先列中也無滿足條件者，則無升級目標。沿用第 $`2`$ 節的記號，寫作 $`U(i)=-1`$。
此時，若 $`b_i\gt 0`$ 且 $`c_i=0`$，則 $`v_i=v_{P_1(i)}+1`$。

### ◀ 標準化時截去的尾部範圍

設 $`\eta'=Q_1+\cdots+Q_m`$ 是主項之和。從末尾開始依次截去小於 $`\Omega_{\eta+1}`$ 的主項，直至不再滿足此條件。剩餘部分記為 $`T`$。

- 若所有 $`Q_j`$ 都小於 $`\Omega_{\eta+1}`$，則 $`T=0`$。空和也屬於此情況。
- 否則令 $`k=\max\{j\mid Q_j\geq\Omega_{\eta+1}\}`$，並取 $`T=Q_1+\cdots+Q_k`$。

## 定義變更

### ★ 父列的判定

- 若 $`M_{q,r}\geq M_{i,r}`$，則檢查下一個候選列。
- 若 $`M_{q,r}\lt M_{i,r}`$，則令 $`P_r(i)=q`$。

### ★ 將升級目標列從和中排除的條件

若列 $`n`$ 的子列 $`i`$ 是某一列的升級目標，且 $`D_i\ne\varnothing`$，則與最後一個子列比較的基準由父列 $`n`$ 改為列 $`i`$ 本身。

- 第 $`2`$ 節中，若 $`C_{\max D_i}=B_n=(a_n+1,b_n,1)`$ 則排除。
- 第 $`3`$ 節中，若 $`C_{\max D_i}=B_i=(a_i+1,b_i,1)`$ 則排除。

對於 $`C_i=B_n`$ 的情形，以及作為升級目標且滿足 $`D_i=\varnothing`$ 的情形，仍予以排除。

### ★ 標準化時改寫所用的值

當 $`\gamma=\psi_\eta(\eta')+\gamma'`$、$`\beta\lt \eta'`$、$`\gamma\gt \Omega_\alpha`$ 時，將第 $`2`$ 節的商 $`\delta`$ 替換為上述 $`T`$。

```math
s(\alpha,\beta,\gamma)
=s\bigl(\alpha,T\oplus(\psi_\eta(\eta')\ominus\psi_\eta(T)),\gamma'\bigr).
```

$`\oplus`$ 和 $`\ominus`$ 遵循[項的運算](proof/zh-Hant/translation.md#項的運算)。

# 4. koteitan/trio

## 新增定義

### 從 TSS 到 EBP 的轉換映射

根據第 $`3`$ 節的求值規則，定義將小於 SRO 的標準三元數列 $`M\in\mathcal M`$ 轉換為擴展 Buchholz $`\psi`$ 函數的可數標準項 $`E(M)\in\mathcal P`$ 的映射。

```math
E\colon\mathcal M\longrightarrow\mathcal P,\qquad
M\longmapsto\Sigma(o_i\mid 0\leq i\lt \ell,\ C_i=(0,0,0)).
```

根據[從 TSS 到 EBP 的轉換映射的定義](proof/zh-Hant/translation.md#列的下標與值)，將零列的值 $`o_i`$ 按列號遞增的順序，用[每一步都標準化的求和運算](proof/zh-Hant/translation.md#標準化) $`\Sigma`$ 相加。

## 定義變更

### 標準化的時機

在第 $`3`$ 節中，將所有零列的值相加後只進行一次標準化。本文則在計算的每一步都應用同一個標準化運算 $`\sigma`$。

- 若求下標 $`v_i`$ 的公式右邊為 $`V`$，則令 $`v_i=\sigma(V)`$。
- 從左向右求和，每加一項都進行標準化。令 $`\Sigma()=0`$，$`\Sigma(X_1,\ldots,X_m,X)=\sigma(\Sigma(X_1,\ldots,X_m)\oplus X)`$。
- 列值取 $`o_i=\sigma\bigl(\psi_{v_i}(\Sigma(o_j\mid j\in D_i^*))\bigr)`$。
- 整個矩陣的值也用相同的求和運算，即 $`E(M)=\Sigma(o_i\mid C_i=(0,0,0))`$。

### 非標準矩陣產生不同結果的例子

以下矩陣不在[標準三元數列](proof/zh-Hant/tss.md#標準三元數列)的範圍內。應用兩種求值規則會得到不同的結果。

```math
M=(0,0,0)(1,0,0)(2,0,0)(3,1,0)(1,0,0)(2,1,0).
```

令 $`A=\psi_0(\Omega_1)=\varepsilon_0`$，$`B=\psi_0(A)`$。差異出現在將首列的兩個子列的值相加時。

- **第 $`3`$ 節**　按標準化前的項的序有 $`B\lt A`$，故 $`B\oplus A=A`$。最終值為 $`\sigma(\psi_0(A))=A=\varepsilon_0`$。
- **本文**　由於加法前已有 $`\sigma(B)=A`$，和中保留 $`A+A`$。最終值為 $`\sigma(\psi_0(A+A))=\psi_0(\Omega_1+\varepsilon_0)`$。

### 標準矩陣的比較

對小於 SRO 的標準三元數列，尚未發現第 $`3`$ 節與本文的定義給出不同最終值的例子。計入下標中的出現次數，在 $`\psi`$ 至多出現 $`9`$ 次的可數標準項所對應的 $`15{,}891`$ 個矩陣上，最終值全部一致。
