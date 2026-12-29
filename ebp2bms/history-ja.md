[← Back](../README.md) | [Chinese (Simplified)](history-zh-Hans.md) | [Chinese (Traditional)](history-zh-Hant.md) | [English](history.md) | [Japanese](history-ja.md) | [Korean](history-ko.md)

# トリオ数列と拡張ブーフホルツの ψ の対応（定義の違い）

- ← は、左隣と同じ定義を示す。
- ◀ は、左隣で未定義だった値や条件を定めたことを示す。
- ★ は、その行の規則だけを左隣から変更すると、変換結果が変わる行列があることを示す。

| 内容 | 1. [Ytosk 氏の Fandom 記事](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO) | 2. Ytosk の Miro の図（非公開） | 3. [hemisemidemipresent 氏の JavaScript 版](https://github.com/hemisemidemipresent/bms) | 4. [今回の定義](proof/ja/translation.md) |
|---|---|---|---|---|
| 定義日 | 2020/9/6 | 2024/6/3 | [2026/5/19](https://github.com/hemisemidemipresent/bms/commit/3a36161111bd835a7dcfbf8321826a79d939387c) | 2026/12/29 |
| 空行列の値 | 未定義 | ◀ $`0`$ | ← | ← |
| 第 $`2`$ 成分が $`0`$ の列の添字 | 本文では未定義（例表では $`0`$） | ◀ $`0`$ | ← | ← |
| 末尾の列のアップグレード | 未定義 | ◀ なし | ← | ← |
| 直後の列にも祖先にもアップグレード先がない場合 | 未定義 | 候補が尽きた直後の判定が曖昧 | ◀ アップグレードなし | ← |
| 標準化で $`\eta'`$ から切り離す末尾の範囲 | 商と余りへの分解は使わない | $`\eta'=\Omega_{\eta+1}\cdot\delta+\delta'`$ とするが、余り $`\delta'`$ の上限は未指定 | ◀ $`\Omega_{\eta+1}`$ 未満の主項が続く末尾を切り離す | ← |
| 零列 $`(0,0,0)`$ が複数ある場合の行列の値 | 先頭列の値 | ★ すべての零列の値の和 | ← | ← |
| 親の候補と比較する成分が等しい場合 | 親にしない | ★ 親にする（図の不等号どおり） | ★ 親にしない | ← |
| 親 $`(a,b,c)`$ の子 $`(x,y,z)`$ がアップグレード先で、さらに子を持つとき、$`(x,y,z)`$ を和から除く条件 | その子がすべて第 $`3`$ 成分に $`1`$ を持つ | ★ 最後の子が $`(a+1,b,1)`$ | ★ 最後の子が $`(x+1,y,1)`$ | ← |
| 標準化の書き換えに使う値 | 共終数などの条件を満たすとき、内側の引数を使う | ★ 商 $`\delta`$ を使う | ★ $`\eta'`$ から末尾を除いた部分を使う | ← |
| 逆写像 $`F`$（EBP から TSS へ） | 未定義 | ← | ← | ◀ 可算標準項 $`X`$ に対し、$`E(M)=X`$ となる標準トリオ数列 $`M`$ を[探索する](proof/ja/translation.md#項からトリオ数列への翻訳) |

# 1. [Ytosk の Fandom 記事](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO)

## 定義

次の行列 $`S`$ から展開で得られる $`S`$ 未満の標準トリオ数列 $`M`$ を対象とする。

```math
S=(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0).
```

$`M=C_0\cdots C_{\ell-1}`$ とし、$`C_i=(a_i,b_i,c_i)`$ と書く。
列 $`i`$ の $`\psi`$ の添字を $`v_i=v(M,i)`$、列の値を $`o_i=o(M,i)`$ とする。
**行列全体の値は先頭列の値 $`E(M)=o_0`$** とする。空行列の値は指定されていない。

### 親と子

[記事が参照する BMS の定義](https://googology.fandom.com/wiki/Bashicu_matrix_system#Definition_with_mathematical_equations)に従い、列 $`i`$ の親 $`P_r(i)`$ を行番号 $`r=0,1,2`$ の順に定める。

- $`r=0`$ ならば、$`i-1,i-2,\ldots,0`$ の順に調べ、初めて $`a_j\lt a_i`$ となる列 $`j`$ を $`P_0(i)`$ とする。
- $`r=1`$ ならば、$`P_0(i),P_0^2(i),\ldots`$ の順に調べ、初めて $`b_j\lt b_i`$ となる列 $`j`$ を $`P_1(i)`$ とする。
- $`r=2`$ ならば、$`P_1(i),P_1^2(i),\ldots`$ の順に調べ、初めて $`c_j\lt c_i`$ となる列 $`j`$ を $`P_2(i)`$ とする。
- 該当する列がなければ、その行の親は存在しない。

列 $`i`$ の子の集合を $`D_i=\{j\mid P_0(j)=i\}`$ とする。以下、列についての和は列番号の小さい順に取る。

### 添字

列 $`i+1`$ が直前の列 $`i`$ をアップグレードする条件を $`A_i`$ と略記する。

```math
A_i\iff c_i=0\ \land\ c_{i+1}=1\ \land\ b_{i+1}=b_i\space
\land\ \exists m\,\bigl(P_1(i)\lt m\lt i\ \land\ C_m=C_{i+1}\bigr).
```

$`v_i`$ を次のうち該当する条件をすべて満たす最小の順序数とする。

- $`c_i=0`$ のとき
  - $`v_i\geq v_{P_1(i)}+1`$。
  - $`A_i`$ ならば、$`v_i\geq v_{i+1}`$。
  - $`m=P_0^k(i)`$ となる $`k\geq 1`$ があり、$`c_m=1`$、$`c_{P_0(m)}=0`$、$`b_m=b_i`$ を満たす最大の $`m`$ を取る。$`a_{i+1}\gt a_m`$ ならば、$`v_i\geq v_m`$。
- $`c_i=1`$ のとき
  - $`v_i\geq v_{P_2(i)}+\omega`$。
  - $`j\in D_i`$ かつ $`c_j=1`$ ならば、$`v_i\geq v_j`$。
  - $`p=P_0(i)`$、$`c_p=1`$ ならば、$`M_{\lt i}=C_0\cdots C_{i-1}`$、$`\Sigma_i=\sum_{j\in D_i}o_j`$ とおき、$`v_i\geq v(M_{\lt i},p)\cdot\omega^{\omega^{\Sigma_i}}`$。

$`c_i=0`$ の三条件について、順に、親 $`P_1(i)`$ がない場合、次の列がない場合、候補となる祖先がない場合の扱いは本文に指定がない。記事の例表では $`b_i=0`$ の列の添字は $`0`$ である。

### 列の値

列 $`n`$ の子 $`i\in D_n`$ のうち、次のいずれかを満たす列を除いた集合を $`D_n^*`$ とする。

- $`c_n=c_i=1`$。
- $`A_{i-1}`$ が成り立ち、すべての $`j\in D_i`$ について $`c_j=1`$。$`D_i=\varnothing`$ のときもこの全称条件は成り立つ。

標準化を $`\sigma`$ と書く。列の値 $`o_n`$ と記事中の標準化前の式 $`\mathrm{NSE}(M,n)`$ はそれぞれ次のとおりである。

```math
\begin{aligned}
o_n&=\sigma\left(\psi_{v_n}\left(\sum_{i\in D_n^*}o_i\right)\right),\cr
\mathrm{NSE}(M,n)&=\psi_{v_n}\left(\sum_{i\in D_n^*}\mathrm{NSE}(M,i)\right).
\end{aligned}
```

### 標準化

$`\sigma(0)=0`$ とする。記事では次の二つの書き換え式に対して、共通の条件を次のように記している。$`\mathrm{cf}`$ は共終数、$`\mathrm{card}`$ は濃度を表す。

- $`\sigma(\gamma_1)\lt \sigma(\gamma_2)`$。
- $`i=1,2`$ のそれぞれについて、$`\mathrm{cf}(\sigma(\gamma_i))\gt \max\{\Omega_{\sigma(\alpha)},\Omega_{\sigma(\beta)}\}`$。
- $`\mathrm{card}(\sigma(\gamma_3))\lt \Omega_{\beta+1}`$。
- $`\sigma(\gamma_4)\lt \sigma(\gamma_5)`$、$`\mathrm{cf}(\gamma_4)=\Omega_{\gamma_1}`$、$`\mathrm{cf}(\gamma_5)=\Omega_{\gamma_2}`$。

これらの条件のもとで、

```math
\begin{aligned}
\sigma\bigl(\psi_\alpha(\gamma_1+\psi_\beta(\gamma_2)+\gamma_3)\bigr)
&=\sigma\bigl(\psi_\alpha(\sigma(\gamma_2)+\sigma(\gamma_3))\bigr),\cr
\sigma\bigl(\psi_\alpha(\gamma_4+\psi_{\psi_\beta(\gamma_5)}(0)+\gamma_3)\bigr)
&=\sigma\bigl(\psi_{\sigma(\alpha)}(\sigma(\gamma_5)+\sigma(\gamma_3))\bigr).
\end{aligned}
```

いずれの書き換えも適用しない場合は次のように定める。

- 主項ならば、$`\sigma(\psi_\alpha(\gamma))=\psi_{\sigma(\alpha)}(\sigma(\gamma))`$。
- 和ならば、$`\sigma(\alpha+\beta)=\sigma(\alpha)+\sigma(\beta)`$。

# 2. Ytosk の Miro の図（非公開）

## 新規定義部分

- ◀ **空行列**　$`E(\varnothing)=0`$。
- ◀ **第 $`2`$ 成分が $`0`$ の列**　$`b_i=0`$ ならば $`v_i=0`$。
- ◀ **末尾の列**　列 $`i`$ のアップグレード先を $`U(i)`$ と書く。$`i=\ell-1`$ ならば $`U(i)=-1`$ とする。$`-1`$ はアップグレード先がないことを表す。

## 定義変更部分

### ★ 行列全体の値

先頭列だけを取る規則を、すべての零列を対象にする規則に変更する。

```math
E(M)=\sigma\left(\sum_{\substack{0\leq i\lt \ell\cr  C_i=(0,0,0)}}o_i\right).
```

### ★ 親の判定

列 $`i`$ の第 $`r`$ 行の成分を $`M_{i,r}`$ と書く。候補を調べる順序は第 $`1`$ 章と同じである。

- 候補 $`q`$ について $`M_{q,r}\gt M_{i,r}`$ ならば、次の候補に進む。
- $`M_{q,r}\leq M_{i,r}`$ ならば、$`P_r(i)=q`$ とする。図の不等号どおりに読むと、成分が等しい場合もここに含まれる。

### ★ アップグレード先になった列を和から除く条件

$`b_i=0`$、$`c_i=1`$、$`i=\ell-1`$ のいずれかならば、$`U(i)=-1`$ とする。それ以外では $`p=P_1(i)`$、$`L=(a_p+1,b_i,c_p+1)`$ とおく。

- $`P_1(i+1)=p`$ かつ $`C_{i+1}=L`$ ならば、$`U(i)=i+1`$。
- それ以外では $`P_0(i),P_0^2(i),\ldots`$ の順に調べ、$`P_1(q)=p`$、$`C_q=L`$、$`a_q\lt a_{i+1}`$ を満たす最初の列 $`q`$ を $`U(i)`$ とする。候補が尽きた直後の判定は第 $`3`$ 章で扱う。

$`B_i=(a_i+1,b_i,1)`$ とおく。列 $`n`$ の子 $`i\in D_n`$ について、次のいずれかに当たるものを除いた集合を $`D_n^*`$ とする。

- $`C_i=B_n`$。
- ある $`k`$ について $`U(k)=i`$ であり、さらに次のどちらかが成り立つ。
  - $`D_i=\varnothing`$。
  - $`D_i\ne\varnothing`$ かつ $`C_{\max D_i}=B_n`$。比較の基準は親 $`n`$ である。

### 添字と列の値

上の $`U(i)`$ と $`D_i^*`$ を使って、$`v_i`$ と $`o_i`$ を次のように求める。

- $`b_i=0`$ ならば、$`v_i=0`$。
- $`b_i\gt 0`$ かつ $`c_i=0`$ のとき
  - $`U(i)=-1`$ ならば、$`v_i=v_{P_1(i)}+1`$。
  - $`U(i)\geq 0`$ ならば、$`v_{U(i)}`$ の末尾の加法主項を $`\omega^\alpha`$ とし、$`v_i=v_{P_1(i)}+\omega^\alpha`$。
- $`b_i\gt 0`$ かつ $`c_i=1`$ ならば、$`\rho=1+\sum_{j\in D_i,\ C_j=B_i}\omega^{\sum_{k\in D_j}o_k}`$ とおき、$`v_i=v_{P_1(i)}+\omega^\rho`$。
- いずれの場合も、$`o_i=\psi_{v_i}\left(\sum_{j\in D_i^*}o_j\right)`$。

### ★ 標準化の書き換えに使う値

$`\psi_\alpha`$ の引数のうち処理済みの部分を $`\beta`$、残りを $`\gamma`$ とし、$`s(\alpha,\beta,\gamma)`$ を次のように定める。

- $`\gamma=0`$ ならば、$`s(\alpha,\beta,0)=\psi_\alpha(\beta)`$。
- $`\gamma=\psi_\eta(\eta')+\gamma'`$ ならば、$`\eta'=\Omega_{\eta+1}\cdot\delta+\delta'`$ と分解する。図には余り $`\delta'`$ の上限が記されていない。
  - $`\beta\lt \eta'`$ かつ $`\gamma\gt \Omega_\alpha`$ ならば、商 $`\delta`$ を使って $`s(\alpha,\beta,\gamma)=s(\alpha,\delta+(\psi_\eta(\eta')-\psi_\eta(\delta)),\gamma')`$ とする。ここで $`-`$ は左からの減法である。
  - それ以外ならば、$`s(\alpha,\beta,\gamma)=s(\alpha,\beta+\psi_\eta(\eta'),\gamma')`$。

標準化は次のように定める。

- $`\sigma(0)=0`$。
- $`\sigma(\psi_\beta(\gamma)+R)=s(\sigma(\beta),0,\sigma(\gamma))+\sigma(R)`$。

# 3. [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms)

## 新規定義部分

### ◀ アップグレード先が見つからない場合

直後の列が条件を満たさず、祖先にも条件を満たす列がなければ、アップグレード先はない。第 $`2`$ 章と同じ記号で $`U(i)=-1`$ と書く。
このとき $`b_i\gt 0`$ かつ $`c_i=0`$ ならば、$`v_i=v_{P_1(i)}+1`$ となる。

### ◀ 標準化で切り離す末尾の範囲

$`\eta'=Q_1+\cdots+Q_m`$ を主項の和とする。$`\Omega_{\eta+1}`$ 未満の主項が末尾から続く限り、それらを切り離す。残った部分を $`T`$ とする。

- すべての $`Q_j`$ が $`\Omega_{\eta+1}`$ 未満ならば、$`T=0`$。空和もこの場合に含める。
- それ以外ならば、$`k=\max\{j\mid Q_j\geq\Omega_{\eta+1}\}`$ とおき、$`T=Q_1+\cdots+Q_k`$ とする。

## 定義変更部分

### ★ 親の判定

- $`M_{q,r}\geq M_{i,r}`$ ならば、次の候補に進む。
- $`M_{q,r}\lt M_{i,r}`$ ならば、$`P_r(i)=q`$ とする。

### ★ アップグレード先になった列を和から除く条件

列 $`n`$ の子 $`i`$ がある列のアップグレード先であり、$`D_i\ne\varnothing`$ の場合、最後の子との比較の基準を親 $`n`$ から列 $`i`$ 自身に変更する。

- 第 $`2`$ 章では、$`C_{\max D_i}=B_n=(a_n+1,b_n,1)`$ ならば除く。
- 第 $`3`$ 章では、$`C_{\max D_i}=B_i=(a_i+1,b_i,1)`$ ならば除く。

$`C_i=B_n`$ の場合と、アップグレード先で $`D_i=\varnothing`$ の場合は、引き続き除く。

### ★ 標準化の書き換えに使う値

$`\gamma=\psi_\eta(\eta')+\gamma'`$、$`\beta\lt \eta'`$、$`\gamma\gt \Omega_\alpha`$ の場合、第 $`2`$ 章の商 $`\delta`$ を、上で定めた $`T`$ に置き換える。

```math
s(\alpha,\beta,\gamma)
=s\bigl(\alpha,T\oplus(\psi_\eta(\eta')\ominus\psi_\eta(T)),\gamma'\bigr).
```

$`\oplus`$ と $`\ominus`$ は[項の演算](proof/ja/translation.md#項の演算)に従う。

# 4. koteitan/trio

## 新規定義部分

### TSS から EBP への変換写像

第 $`3`$ 章の評価規則をもとに、SRO 未満の標準トリオ数列 $`M\in\mathcal M`$ を、拡張ブーフホルツの $`\psi`$ による可算標準項 $`E(M)\in\mathcal P`$ に変換する写像を定める。

```math
E\colon\mathcal M\longrightarrow\mathcal P,\qquad
M\longmapsto\Sigma(o_i\mid 0\leq i\lt \ell,\ C_i=(0,0,0)).
```

[TSS から EBP への変換写像の定義](proof/ja/translation.md#列の添字と値)では、零列の値 $`o_i`$ を列番号の小さい順に、[各段で標準化する和](proof/ja/translation.md#標準化) $`\Sigma`$ で足す。

## 定義変更部分

### 標準化の時点

第 $`3`$ 章では、零列の値をすべて足した後に一度だけ標準化する。今回は同じ標準化 $`\sigma`$ を計算の各段で適用する。

- 添字 $`v_i`$ を求める式の右辺が $`V`$ ならば、$`v_i=\sigma(V)`$ とする。
- 和は左から順に、項を一つ加えるたびに標準化する。$`\Sigma()=0`$、$`\Sigma(X_1,\ldots,X_m,X)=\sigma(\Sigma(X_1,\ldots,X_m)\oplus X)`$ とする。
- 列の値は $`o_i=\sigma\bigl(\psi_{v_i}(\Sigma(o_j\mid j\in D_i^*))\bigr)`$ とする。
- 行列全体の値も同じ和を使い、$`E(M)=\Sigma(o_i\mid C_i=(0,0,0))`$ とする。

### 非標準行列で結果が異なる例

次の行列は[標準トリオ数列](proof/ja/tss.md#標準トリオ数列)の範囲外だが、両方の評価規則を適用すると結果が異なる。

```math
M=(0,0,0)(1,0,0)(2,0,0)(3,1,0)(1,0,0)(2,1,0).
```

$`A=\psi_0(\Omega_1)=\varepsilon_0`$、$`B=\psi_0(A)`$ とおく。先頭列の二つの子の値を足すときに差が生じる。

- **第 $`3`$ 章**　標準化前の項の順序では $`B\lt A`$ なので、$`B\oplus A=A`$ となる。最終値は $`\sigma(\psi_0(A))=A=\varepsilon_0`$ である。
- **今回**　加算の前に $`\sigma(B)=A`$ となるので、和には $`A+A`$ が残る。最終値は $`\sigma(\psi_0(A+A))=\psi_0(\Omega_1+\varepsilon_0)`$ である。

### 標準行列での比較

SRO 未満の標準トリオ数列では、第 $`3`$ 章と今回の定義で最終値が異なる例は見つかっていない。添字の中も含めて $`\psi`$ の出現数が $`9`$ 個以下の可算標準項に対応する $`15{,}891`$ 個の行列では、すべて最終値が一致した。
