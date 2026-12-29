[← Back](../README.md) | [Chinese (Simplified)](history-zh-Hans.md) | [Chinese (Traditional)](history-zh-Hant.md) | [English](history.md) | [Japanese](history-ja.md) | [Korean](history-ko.md)

# 트리오 수열과 확장 부흐홀츠 ψ의 대응(정의의 차이)

- ← 는 바로 왼쪽과 같은 정의를 나타낸다.
- ◀ 는 바로 왼쪽에서 정의되지 않은 값이나 조건을 새로 정했음을 나타낸다.
- ★ 는 바로 왼쪽과 비교하여 해당 행의 규칙만 바꿔도 변환 결과가 달라지는 행렬이 있음을 나타낸다.

| 내용 | 1. [Ytosk의 Fandom 글](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO) | 2. Ytosk의 Miro 그림(비공개) | 3. [hemisemidemipresent의 JavaScript 구현](https://github.com/hemisemidemipresent/bms) | 4. [이번 정의](proof/ko/translation.md) |
|---|---|---|---|---|
| 정의 날짜 | 2020/9/6 | 2024/6/3 | [2026/5/19](https://github.com/hemisemidemipresent/bms/commit/3a36161111bd835a7dcfbf8321826a79d939387c) | 2026/12/29 |
| 빈 행렬의 값 | 미정의 | ◀ $`0`$ | ← | ← |
| 제 $`2`$ 성분이 $`0`$ 인 열의 첨자 | 본문에서는 미정의(예시 표에서는 $`0`$) | ◀ $`0`$ | ← | ← |
| 마지막 열의 업그레이드 | 미정의 | ◀ 없음 | ← | ← |
| 바로 다음 열과 조상 모두 업그레이드 대상이 아닌 경우 | 미정의 | 후보가 소진된 직후 판정이 모호함 | ◀ 업그레이드 없음 | ← |
| 표준화에서 $`\eta'`$ 로부터 잘라 내는 끝부분의 범위 | 몫과 나머지로 분해하지 않음 | $`\eta'=\Omega_{\eta+1}\cdot\delta+\delta'`$ 로 두지만 나머지 $`\delta'`$ 의 상계는 미지정 | ◀ $`\Omega_{\eta+1}`$ 미만의 주항이 이어지는 끝부분을 잘라 냄 | ← |
| 영열 $`(0,0,0)`$ 이 여러 개일 때의 행렬 값 | 첫 열의 값 | ★ 모든 영열의 값의 합 | ← | ← |
| 부모 후보와 비교하는 성분이 같은 경우 | 부모로 삼지 않음 | ★ 부모로 삼음(그림의 부등호를 그대로 해석) | ★ 부모로 삼지 않음 | ← |
| 부모 $`(a,b,c)`$ 의 자식 $`(x,y,z)`$ 가 업그레이드 대상이고 다시 자식을 가질 때 $`(x,y,z)`$ 를 합에서 제외하는 조건 | 그 자식들의 제 $`3`$ 성분이 모두 $`1`$ | ★ 마지막 자식이 $`(a+1,b,1)`$ | ★ 마지막 자식이 $`(x+1,y,1)`$ | ← |
| 표준화의 재작성에 쓰는 값 | 공종도 등의 조건을 만족하면 안쪽 인수를 사용 | ★ 몫 $`\delta`$ 사용 | ★ $`\eta'`$ 에서 끝부분을 뺀 부분을 사용 | ← |
| 역함수 $`F`$ (EBP에서 TSS로) | 미정의 | ← | ← | ◀ 가산 표준항 $`X`$ 에 대해 $`E(M)=X`$ 인 표준 트리오 수열 $`M`$ 을 [탐색](proof/ko/translation.md#항에서-트리오-수열로의-번역) |

# 1. [Ytosk의 Fandom 글](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO)

## 정의

다음 행렬 $`S`$ 에서 전개하여 얻는 $`S`$ 미만의 표준 트리오 수열 $`M`$ 을 대상으로 한다.

```math
S=(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0).
```

$`M=C_0\cdots C_{\ell-1}`$ 이라 하고 $`C_i=(a_i,b_i,c_i)`$ 로 쓴다.
열 $`i`$ 에서 $`\psi`$ 의 첨자를 $`v_i=v(M,i)`$, 열의 값을 $`o_i=o(M,i)`$ 라 하자.
**행렬 전체의 값은 첫 열의 값 $`E(M)=o_0`$** 으로 정의한다. 빈 행렬의 값은 지정되지 않았다.

### 부모와 자식

[글에서 참조하는 BMS의 정의](https://googology.fandom.com/wiki/Bashicu_matrix_system#Definition_with_mathematical_equations)에 따라 열 $`i`$ 의 부모 $`P_r(i)`$ 를 행 번호 $`r=0,1,2`$ 순서로 정의한다.

- $`r=0`$ 이면 $`i-1,i-2,\ldots,0`$ 순서로 조사하여 처음으로 $`a_j\lt a_i`$ 인 열 $`j`$ 를 $`P_0(i)`$ 라 한다.
- $`r=1`$ 이면 $`P_0(i),P_0^2(i),\ldots`$ 순서로 조사하여 처음으로 $`b_j\lt b_i`$ 인 열 $`j`$ 를 $`P_1(i)`$ 라 한다.
- $`r=2`$ 이면 $`P_1(i),P_1^2(i),\ldots`$ 순서로 조사하여 처음으로 $`c_j\lt c_i`$ 인 열 $`j`$ 를 $`P_2(i)`$ 라 한다.
- 해당하는 열이 없으면 해당 행의 부모는 존재하지 않는다.

열 $`i`$ 의 자식 집합을 $`D_i=\{j\mid P_0(j)=i\}`$ 라 하자. 이하 열에 관한 합은 열 번호가 작은 순서대로 취한다.

### 첨자

열 $`i+1`$ 이 바로 앞의 열 $`i`$ 를 업그레이드하는 조건을 $`A_i`$ 로 줄여 쓴다.

```math
A_i\iff c_i=0\ \land\ c_{i+1}=1\ \land\ b_{i+1}=b_i\space
\land\ \exists m\,\bigl(P_1(i)\lt m\lt i\ \land\ C_m=C_{i+1}\bigr).
```

$`v_i`$ 를 아래의 해당 조건을 모두 만족하는 최소 서수라 하자.

- $`c_i=0`$ 일 때
  - $`v_i\geq v_{P_1(i)}+1`$.
  - $`A_i`$ 이면 $`v_i\geq v_{i+1}`$ 이다.
  - $`m=P_0^k(i)`$ 인 $`k\geq 1`$ 가 있고 $`c_m=1`$, $`c_{P_0(m)}=0`$, $`b_m=b_i`$ 를 만족하는 최대의 $`m`$ 을 택한다. $`a_{i+1}\gt a_m`$ 이면 $`v_i\geq v_m`$ 이다.
- $`c_i=1`$ 일 때
  - $`v_i\geq v_{P_2(i)}+\omega`$.
  - $`j\in D_i`$ 이고 $`c_j=1`$ 이면 $`v_i\geq v_j`$ 이다.
  - $`p=P_0(i)`$, $`c_p=1`$ 이면 $`M_{\lt i}=C_0\cdots C_{i-1}`$, $`\Sigma_i=\sum_{j\in D_i}o_j`$ 라 놓고 $`v_i\geq v(M_{\lt i},p)\cdot\omega^{\omega^{\Sigma_i}}`$ 으로 둔다.

$`c_i=0`$ 의 세 조건에서 차례대로 부모 $`P_1(i)`$ 가 없을 때, 다음 열이 없을 때, 후보가 되는 조상이 없을 때의 처리는 본문에 명시되지 않았다. 글의 예시 표에서 $`b_i=0`$ 인 열의 첨자는 $`0`$ 이다.

### 열의 값

열 $`n`$ 의 자식 $`i\in D_n`$ 중 다음 조건 중 하나를 만족하는 열을 제외한 집합을 $`D_n^*`$ 로 둔다.

- $`c_n=c_i=1`$.
- $`A_{i-1}`$ 이 성립하고 모든 $`j\in D_i`$ 에 대해 $`c_j=1`$ 이다. $`D_i=\varnothing`$ 일 때도 이 전칭 조건은 성립한다.

표준화를 $`\sigma`$ 로 쓴다. 열의 값 $`o_n`$ 과 글에 나타나는 표준화 전의 식 $`\mathrm{NSE}(M,n)`$ 은 각각 다음과 같다.

```math
\begin{aligned}
o_n&=\sigma\left(\psi_{v_n}\left(\sum_{i\in D_n^*}o_i\right)\right),\cr
\mathrm{NSE}(M,n)&=\psi_{v_n}\left(\sum_{i\in D_n^*}\mathrm{NSE}(M,i)\right).
\end{aligned}
```

### 표준화

$`\sigma(0)=0`$ 이라 하자. 글에서는 다음 두 재작성 식에 대한 공통 조건을 아래와 같이 적고 있다. $`\mathrm{cf}`$ 는 공종도를, $`\mathrm{card}`$ 는 기수성을 나타낸다.

- $`\sigma(\gamma_1)\lt \sigma(\gamma_2)`$.
- $`i=1,2`$ 각각에 대해 $`\mathrm{cf}(\sigma(\gamma_i))\gt \max\{\Omega_{\sigma(\alpha)},\Omega_{\sigma(\beta)}\}`$ 이다.
- $`\mathrm{card}(\sigma(\gamma_3))\lt \Omega_{\beta+1}`$.
- $`\sigma(\gamma_4)\lt \sigma(\gamma_5)`$, $`\mathrm{cf}(\gamma_4)=\Omega_{\gamma_1}`$, $`\mathrm{cf}(\gamma_5)=\Omega_{\gamma_2}`$.

이 조건들 아래에서 다음을 얻는다.

```math
\begin{aligned}
\sigma\bigl(\psi_\alpha(\gamma_1+\psi_\beta(\gamma_2)+\gamma_3)\bigr)
&=\sigma\bigl(\psi_\alpha(\sigma(\gamma_2)+\sigma(\gamma_3))\bigr),\cr
\sigma\bigl(\psi_\alpha(\gamma_4+\psi_{\psi_\beta(\gamma_5)}(0)+\gamma_3)\bigr)
&=\sigma\bigl(\psi_{\sigma(\alpha)}(\sigma(\gamma_5)+\sigma(\gamma_3))\bigr).
\end{aligned}
```

어느 재작성도 적용하지 않으면 다음과 같이 정한다.

- 주항이면 $`\sigma(\psi_\alpha(\gamma))=\psi_{\sigma(\alpha)}(\sigma(\gamma))`$ 이다.
- 합이면 $`\sigma(\alpha+\beta)=\sigma(\alpha)+\sigma(\beta)`$ 이다.

# 2. Ytosk의 Miro 그림(비공개)

## 새로 정의한 부분

- ◀ **빈 행렬** $`E(\varnothing)=0`$.
- ◀ **제 $`2`$ 성분이 $`0`$ 인 열** $`b_i=0`$ 이면 $`v_i=0`$ 이다.
- ◀ **마지막 열** 열 $`i`$ 의 업그레이드 대상을 $`U(i)`$ 라 쓴다. $`i=\ell-1`$ 이면 $`U(i)=-1`$ 라 둔다. $`-1`$ 은 업그레이드 대상이 없음을 나타낸다.

## 정의를 변경한 부분

### ★ 행렬 전체의 값

첫 열만 취하는 규칙을 모든 영열을 대상으로 하는 규칙으로 바꾼다.

```math
E(M)=\sigma\left(\sum_{\substack{0\leq i\lt \ell\cr  C_i=(0,0,0)}}o_i\right).
```

### ★ 부모의 판정

열 $`i`$ 의 제 $`r`$ 행 성분을 $`M_{i,r}`$ 라 쓴다. 후보를 조사하는 순서는 제 $`1`$ 장과 같다.

- 후보 $`q`$ 에 대해 $`M_{q,r}\gt M_{i,r}`$ 이면 다음 후보로 넘어간다.
- $`M_{q,r}\leq M_{i,r}`$ 이면 $`P_r(i)=q`$ 라 한다. 그림의 부등호를 그대로 읽으면 성분이 같은 경우도 여기에 포함된다.

### ★ 업그레이드 대상이 된 열을 합에서 제외하는 조건

$`b_i=0`$, $`c_i=1`$, $`i=\ell-1`$ 중 하나라도 성립하면 $`U(i)=-1`$ 라 한다. 그 외에는 $`p=P_1(i)`$, $`L=(a_p+1,b_i,c_p+1)`$ 라 놓는다.

- $`P_1(i+1)=p`$ 이고 $`C_{i+1}=L`$ 이면 $`U(i)=i+1`$ 이다.
- 그 외에는 $`P_0(i),P_0^2(i),\ldots`$ 순서로 조사하여 $`P_1(q)=p`$, $`C_q=L`$, $`a_q\lt a_{i+1}`$ 를 만족하는 첫 열 $`q`$ 를 $`U(i)`$ 라 한다. 후보 소진 직후의 판정은 제 $`3`$ 장에서 다룬다.

$`B_i=(a_i+1,b_i,1)`$ 로 놓는다. 열 $`n`$ 의 자식 $`i\in D_n`$ 중 다음 조건 중 하나에 해당하는 것을 제외한 집합을 $`D_n^*`$ 라 한다.

- $`C_i=B_n`$.
- 어떤 $`k`$ 에 대해 $`U(k)=i`$ 이고 다음 두 조건 중 하나가 추가로 성립한다.
  - $`D_i=\varnothing`$.
  - $`D_i\ne\varnothing`$ 이고 $`C_{\max D_i}=B_n`$ 이다. 비교 기준은 부모 $`n`$ 이다.

### 첨자와 열의 값

위의 $`U(i)`$ 와 $`D_i^*`$ 를 써서 $`v_i`$ 와 $`o_i`$ 를 다음과 같이 구한다.

- $`b_i=0`$ 이면 $`v_i=0`$ 이다.
- $`b_i\gt 0`$ 이고 $`c_i=0`$ 일 때
  - $`U(i)=-1`$ 이면 $`v_i=v_{P_1(i)}+1`$ 이다.
  - $`U(i)\geq 0`$ 이면 $`v_{U(i)}`$ 의 마지막 덧셈 주항을 $`\omega^\alpha`$ 라 하고 $`v_i=v_{P_1(i)}+\omega^\alpha`$ 로 둔다.
- $`b_i\gt 0`$ 이고 $`c_i=1`$ 이면 $`\rho=1+\sum_{j\in D_i,\ C_j=B_i}\omega^{\sum_{k\in D_j}o_k}`$ 라 놓고 $`v_i=v_{P_1(i)}+\omega^\rho`$ 로 둔다.
- 어느 경우에나 $`o_i=\psi_{v_i}\left(\sum_{j\in D_i^*}o_j\right)`$ 이다.

### ★ 표준화의 재작성에 쓰는 값

$`\psi_\alpha`$ 의 인수 중 처리한 부분을 $`\beta`$, 나머지를 $`\gamma`$ 라 하고 $`s(\alpha,\beta,\gamma)`$ 를 다음과 같이 정의한다.

- $`\gamma=0`$ 이면 $`s(\alpha,\beta,0)=\psi_\alpha(\beta)`$ 이다.
- $`\gamma=\psi_\eta(\eta')+\gamma'`$ 이면 $`\eta'=\Omega_{\eta+1}\cdot\delta+\delta'`$ 로 분해한다. 그림에는 나머지 $`\delta'`$ 의 상계가 명시되어 있지 않다.
  - $`\beta\lt \eta'`$ 이고 $`\gamma\gt \Omega_\alpha`$ 이면 몫 $`\delta`$ 를 써서 $`s(\alpha,\beta,\gamma)=s(\alpha,\delta+(\psi_\eta(\eta')-\psi_\eta(\delta)),\gamma')`$ 라 한다. 여기서 $`-`$ 는 왼쪽 뺄셈이다.
  - 그 외에는 $`s(\alpha,\beta,\gamma)=s(\alpha,\beta+\psi_\eta(\eta'),\gamma')`$ 이다.

표준화는 다음과 같이 정의한다.

- $`\sigma(0)=0`$.
- $`\sigma(\psi_\beta(\gamma)+R)=s(\sigma(\beta),0,\sigma(\gamma))+\sigma(R)`$.

# 3. [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms)

## 새로 정의한 부분

### ◀ 업그레이드 대상을 찾지 못한 경우

바로 다음 열이 조건을 만족하지 않고 조상 중에도 조건을 만족하는 열이 없으면 업그레이드 대상은 없다. 제 $`2`$ 장과 같은 기호로 $`U(i)=-1`$ 이라 쓴다.
이때 $`b_i\gt 0`$ 이고 $`c_i=0`$ 이면 $`v_i=v_{P_1(i)}+1`$ 이다.

### ◀ 표준화에서 잘라 내는 끝부분의 범위

$`\eta'=Q_1+\cdots+Q_m`$ 를 주항의 합이라 하자. $`\Omega_{\eta+1}`$ 미만인 주항이 뒤에서부터 이어지는 동안 그 항들을 잘라 낸다. 남은 부분을 $`T`$ 라 한다.

- 모든 $`Q_j`$ 가 $`\Omega_{\eta+1}`$ 미만이면 $`T=0`$ 이다. 빈 합도 이 경우에 포함한다.
- 그 외에는 $`k=\max\{j\mid Q_j\geq\Omega_{\eta+1}\}`$ 라 놓고 $`T=Q_1+\cdots+Q_k`$ 라 한다.

## 정의를 변경한 부분

### ★ 부모의 판정

- $`M_{q,r}\geq M_{i,r}`$ 이면 다음 후보로 넘어간다.
- $`M_{q,r}\lt M_{i,r}`$ 이면 $`P_r(i)=q`$ 라 한다.

### ★ 업그레이드 대상이 된 열을 합에서 제외하는 조건

열 $`n`$ 의 자식 $`i`$ 가 어떤 열의 업그레이드 대상이고 $`D_i\ne\varnothing`$ 인 경우, 마지막 자식과 비교하는 기준을 부모 $`n`$ 에서 열 $`i`$ 자체로 바꾼다.

- 제 $`2`$ 장에서는 $`C_{\max D_i}=B_n=(a_n+1,b_n,1)`$ 이면 제외한다.
- 제 $`3`$ 장에서는 $`C_{\max D_i}=B_i=(a_i+1,b_i,1)`$ 이면 제외한다.

$`C_i=B_n`$ 인 경우 및 업그레이드 대상이면서 $`D_i=\varnothing`$ 인 경우는 계속 제외한다.

### ★ 표준화의 재작성에 쓰는 값

$`\gamma=\psi_\eta(\eta')+\gamma'`$, $`\beta\lt \eta'`$, $`\gamma\gt \Omega_\alpha`$ 인 경우 제 $`2`$ 장의 몫 $`\delta`$ 를 위에서 정의한 $`T`$ 로 바꾼다.

```math
s(\alpha,\beta,\gamma)
=s\bigl(\alpha,T\oplus(\psi_\eta(\eta')\ominus\psi_\eta(T)),\gamma'\bigr).
```

$`\oplus`$ 와 $`\ominus`$ 는 [항의 연산](proof/ko/translation.md#항의-연산)을 따른다.

# 4. koteitan/trio

## 새로 정의한 부분

### TSS에서 EBP로의 변환 사상

제 $`3`$ 장의 평가 규칙에 기초하여 SRO 미만의 표준 트리오 수열 $`M\in\mathcal M`$ 을 확장 부흐홀츠 $`\psi`$ 의 가산 표준항 $`E(M)\in\mathcal P`$ 으로 변환하는 사상을 정의한다.

```math
E\colon\mathcal M\longrightarrow\mathcal P,\qquad
M\longmapsto\Sigma(o_i\mid 0\leq i\lt \ell,\ C_i=(0,0,0)).
```

[TSS에서 EBP로의 변환 사상의 정의](proof/ko/translation.md#열의-첨자와-값)에서는 영열의 값 $`o_i`$ 를 열 번호가 작은 순서대로 [각 단계에서 표준화하는 합](proof/ko/translation.md#표준화) $`\Sigma`$ 로 더한다.

## 정의를 변경한 부분

### 표준화 시점

제 $`3`$ 장에서는 영열의 값을 모두 더한 뒤 한 번만 표준화한다. 이번에는 같은 표준화 $`\sigma`$ 를 계산의 각 단계에 적용한다.

- 첨자 $`v_i`$ 를 구하는 식의 우변이 $`V`$ 이면 $`v_i=\sigma(V)`$ 로 둔다.
- 합은 왼쪽부터 순서대로 항을 하나 더할 때마다 표준화한다. $`\Sigma()=0`$, $`\Sigma(X_1,\ldots,X_m,X)=\sigma(\Sigma(X_1,\ldots,X_m)\oplus X)`$ 라 둔다.
- 열의 값은 $`o_i=\sigma\bigl(\psi_{v_i}(\Sigma(o_j\mid j\in D_i^*))\bigr)`$ 라 한다.
- 행렬 전체의 값에도 같은 합을 사용하여 $`E(M)=\Sigma(o_i\mid C_i=(0,0,0))`$ 라 한다.

### 비표준 행렬에서 결과가 달라지는 예

다음 행렬은 [표준 트리오 수열](proof/ko/tss.md#표준-트리오-수열)의 범위 밖에 있으며 두 평가 규칙을 적용하면 서로 다른 결과가 나온다.

```math
M=(0,0,0)(1,0,0)(2,0,0)(3,1,0)(1,0,0)(2,1,0).
```

$`A=\psi_0(\Omega_1)=\varepsilon_0`$, $`B=\psi_0(A)`$ 라 놓는다. 첫 열의 두 자식의 값을 더할 때 차이가 생긴다.

- **제 $`3`$ 장** 표준화 전의 항 순서에서 $`B\lt A`$ 이므로 $`B\oplus A=A`$ 이다. 최종값은 $`\sigma(\psi_0(A))=A=\varepsilon_0`$ 이다.
- **이번 정의** 덧셈 전에 $`\sigma(B)=A`$ 이 되므로 합에는 $`A+A`$ 가 남는다. 최종값은 $`\sigma(\psi_0(A+A))=\psi_0(\Omega_1+\varepsilon_0)`$ 이다.

### 표준 행렬에서의 비교

SRO 미만의 표준 트리오 수열에서는 제 $`3`$ 장과 이번 정의의 최종값이 다른 예를 찾지 못했다. 첨자 안까지 포함하여 $`\psi`$ 가 $`9`$ 번 이하로 나타나는 가산 표준항에 대응하는 $`15{,}891`$ 개 행렬에서는 최종값이 모두 일치했다.
