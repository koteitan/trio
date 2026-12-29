[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/translation.md) | [Chinese (Traditional)](../zh-Hant/translation.md) | [English](../en/translation.md) | [Japanese](../ja/translation.md) | [Korean](../ko/translation.md)

# 번역 사상의 정의

[개요](../../README-ko.md) · [확장 부흐홀츠 ψ](psi.md) · [트리오 수열 체계](tss.md) · [주요 정리 목록](../../README-ko.md#주요-정리)

먼저 행렬에서 항을 얻는 평가 $`E`$ 를 정의하고, 이어서 평가값이 지정된 항과 일치하는 행렬을 구하는 번역 $`F`$ 를 정의한다.
행렬에서 항으로의 평가는 [Ytosk의 방법](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO)을 바탕으로 각 단계에서 항을 표준화한다. 아래 식들과 원문의 최소성 조건이 일반적으로 동치인지는 아직 증명되지 않았다.

## 항의 연산

주항의 수열을 이어 붙이는 연산과 서수의 덧셈에 대응하는 연산을 구별한다. 후자를 $`X\oplus Y`$ 로 쓰고 보조 연산 $`X\ominus Y`$ 와 함께 다음과 같이 정의한다.

- $`X=0`$ 이면 $`X\oplus Y=Y`$, $`X\ominus Y=0`$ 이다.
- $`Y=0`$ 이면 $`X\oplus Y=X`$, $`X\ominus Y=X`$ 이다.
- $`X=Q+R`$, $`Y=Q'+R'`$, $`Q,Q'\in P`$ 이라 하자.
  - $`Q\lt Q'`$ 이면 $`X\oplus Y=Y`$ 이다. 그 외에는 $`X\oplus Y=Q+(R\oplus Y)`$ 이다.
  - $`Q\gt Q'`$ 이면 $`X\ominus Y=X`$ 이다. 그 외에는 $`X\ominus Y=R\ominus R'`$ 이다.

앞부분과 뒷부분을 잘라 내는 연산 $`H_U,K_U,L`$ 를 다음과 같이 정의한다.

- $`X=0`$ 이면 $`H_U(X)=K_U(X)=L(X)=0`$ 이다.
- $`X=Q+R`$, $`Q\in P`$ 라 하자.
  - $`Q\lt \Omega_U`$ 이면 $`H_U(X)=0`$ 이다. 그 외에는 $`H_U(X)=Q+H_U(R)`$ 이다.
  - $`K_U(R)=0`$ 이고 $`Q\lt \Omega_U`$ 이면 $`K_U(X)=0`$ 이다. 그 외에는 $`K_U(X)=Q+K_U(R)`$ 이다.
  - $`R=0`$ 이면 $`L(X)=Q`$ 이다. 그 외에는 $`L(X)=L(R)`$ 이다.

$`\omega`$ 의 거듭제곱을 나타내는 항 $`W(X)`$ 을 다음과 같이 정의한다.

- $`X\lt \psi_0(\Omega_1)`$ 이면 $`W(X)=\psi_0(X)`$ 이다.
- 그 외에는 $`X=\psi_A(B)+R`$, $`D=H_{A\oplus 1}(B)`$ 라 놓고 $`W(X)=\psi_A(D\oplus(X\ominus\psi_A(D)))`$ 으로 정의한다.

## 표준화

$`\psi_A`$ 의 인수를 왼쪽부터 조립한다. 이미 처리한 부분을 $`B`$, 나머지를 $`X`$ 라 하고 $`J_A(B,X)`$ 를 다음과 같이 정의한다.

- $`X=0`$ 이면 $`J_A(B,X)=\psi_A(B)`$ 이다.
- $`X=\psi_U(V)+R`$ 라 하자.
  - $`B\lt V`$ 이고 $`\Omega_A\lt X`$ 이면 $`D=K_{U\oplus 1}(V)`$ 로 놓고 $`J_A(B,X)=J_A(D\oplus(\psi_U(V)\ominus\psi_U(D)),R)`$ 로 정의한다.
  - 그 외에는 $`J_A(B,X)=J_A(B\oplus\psi_U(V),R)`$ 이다.

표준화 $`\sigma`$ 를 재귀적으로 정의한다.

- $`\sigma(0)=0`$.
- $`X=\psi_A(B)+R`$ 이면 $`\sigma(X)=J_{\sigma(A)}(0,\sigma(B))\oplus\sigma(R)`$ 이다.

유한 수열의 합 $`\Sigma(X_1,\ldots,X_m)`$ 는 왼쪽부터 차례로 표준화한다.

- $`\Sigma()=0`$.
- $`\Sigma(X_1,\ldots,X_m,X)=\sigma(\Sigma(X_1,\ldots,X_m)\oplus X)`$.

열 번호에 대한 $`\Sigma`$ 는 열 번호가 작은 것부터 계산한다. 아래에서는 합에서 제외한 열에 $`0`$ 을 넣어 같은 절차를 적용한다.

## 열의 첨자와 값

열 $`i`$ 의 자식 집합을 $`D_i=\{j\mid P_0(j)=i\}`$, 특수한 모양의 열을 $`B_i=(a_{0i}+1,a_{1i},1)`$ 라 놓는다.

첨자를 올려 주는 열 $`U(i)`$ 를 다음과 같이 정의한다.

- $`a_{1i}=0`$, $`a_{2i}=1`$, $`i+1=\ell`$, $`P_1(i)=\bot`$ 중 하나라도 성립하면 $`U(i)=\bot`$ 이다.
- 그 외에는 $`p=P_1(i)`$, $`C=(a_{0p}+1,a_{1i},a_{2p}+1)`$ 라 놓는다.
  - $`P_1(i+1)=p`$ 이고 $`C_{i+1}=C`$ 이면 $`U(i)=i+1`$ 이다.
  - 그 외에는 $`P_0(i),P_0^2(i),\ldots`$ 순서로 조사하여 $`P_1(j)=p`$, $`C_j=C`$, $`a_{0j}\lt a_{0,i+1}`$ 를 모두 만족하는 최초의 $`j`$ 를 $`U(i)`$ 라 한다.
  - 그런 $`j`$ 가 없으면 $`U(i)=\bot`$ 이다.

자식 $`j\in D_i`$ 중에서 다음 조건 중 하나에 해당하는 것을 제외한 집합을 $`D_i^*`$ 라 한다.

- $`C_j=B_i`$.
- 어떤 $`k`$ 에 대해 $`U(k)=j`$ 이고 다음 두 조건 중 하나가 추가로 성립한다.
  - $`D_j=\varnothing`$.
  - $`D_j\ne\varnothing`$ 이고 $`C_{\max D_j}=B_j`$ 이다.

열 $`i`$ 의 첨자 $`v_i`$ 와 값 $`o_i`$ 를 동시에 정의한다. $`v_\bot=0`$ 라 하자.

- $`a_{1i}=0`$ 이면 $`v_i=0`$ 이다.
- $`a_{1i}\gt 0`$ 이고 $`a_{2i}=0`$ 이라 하자.
  - $`U(i)=\bot`$ 이면 $`v_i=\sigma(v_{P_1(i)}\oplus 1)`$ 이다.
  - $`U(i)\ne\bot`$ 이면 $`v_i=\sigma(v_{P_1(i)}\oplus L(v_{U(i)}))`$ 이다.
- $`a_{1i}\gt 0`$ 이고 $`a_{2i}\gt 0`$ 이라 하자.
  - $`D_i`$ 의 모든 자식을 $`j_1\lt \cdots\lt j_m`$ 로 나열한다. 각각의 $`j\in D_i`$ 에 대해 다음과 같이 정의한다.
    - $`C_j=B_i`$ 이면 $`T_j=W(\Sigma(o_k\mid k\in D_j))`$ 이다.
    - $`C_j\ne B_i`$ 이면 $`T_j=0`$ 이다.
  - $`v_i=\sigma(v_{P_1(i)}\oplus W(\Sigma(1,T_{j_1},\ldots,T_{j_m})))`$.
- 어느 경우에나 $`o_i=\sigma(\psi_{v_i}(\Sigma(o_j\mid j\in D_i^*)))`$ 이다.

$`v_i,o_i`$ 각각에 자연수 $`h(v_i),h(o_i)`$ 를 할당하고 우변에 나타나는 값의 번호가 좌변의 번호보다 엄밀히 작아야 한다고 요구한다. 예를 들어 $`h(v_i)\lt h(o_i)`$ 이고 $`j\in D_i^*`$ 이면 $`h(o_j)\lt h(o_i)`$ 이다.
이 조건에 의해 식을 순환 없이 계산할 수 있다. 행렬 전체의 평가값은 영열들의 값의 합이다.

```math
E(M)=\Sigma(o_i\mid 0\leq i\lt \ell,\ C_i=(0,0,0)).
```

예를 들어 $`M=(0,0,0)(1,1,1)`$ 에서는 $`v_1=W(1)=\omega`$, $`o_1=\psi_\omega(0)=\Omega_\omega`$ 이다.
$`v_0=0`$ 이고 $`D_0^*=\{1\}`$ 이므로 $`E(M)=o_0=\psi_0(\Omega_\omega)`$ 이다.
한편 $`M=(0,0,0)(0,0,0)`$ 에서는 영열이 두 개이므로 $`E(M)=1+1=2`$ 이다.

## 항에서 트리오 수열로의 번역

$`X\in\mathcal P`$ 를 고정한다. $`M\in\mathcal S`$ 에서 시작하여 깊이와 복사 횟수를 제한한 탐색을 $`F_k(X,M)`$ 로 쓴다.
$`\bot`$ 는 이 한도에서는 찾지 못했음을 나타낸다.

- $`k=0`$ 이면 $`F_0(X,M)=\bot`$ 이다.
- $`k\gt 0`$ 라 하자.
  - $`M\ne S`$ 이고 $`E(M)=X`$ 이면 $`F_k(X,M)=M`$ 이다.
  - 그 외에는 $`I=\{i\in\mathbb N\mid i\lt k,\ X\leq E(M[i])\}`$ 라 놓는다.
    - $`I=\varnothing`$ 이면 $`F_k(X,M)=\bot`$ 이다.
    - $`I\ne\varnothing`$ 이면 $`F_k(X,M)=F_{k-1}(X,M[\min I])`$ 이다.

단, 빈 행렬에서는 탐색을 위해 $`\varnothing[i]=\varnothing`$ 로 둔다. 이를 전개의 한 단계로 세지 않는다.
한도를 $`1,2,\ldots`$ 로 늘려 가며 처음 성공했을 때의 행렬을 반환한다.

```math
k_X=\min\{k\geq 1\mid F_k(X,S)\ne\bot\},\qquad F(X)=F_{k_X}(X,S).
```

[탐색의 종료성](graph.md)에 의해 모든 $`X\in\mathcal P`$ 에 대해 $`k_X`$ 가 존재한다.

예를 들어 $`X=0`$ 에서 처음 조사하는 $`S[0]=(0,0,0)`$ 의 평가값은 $`1`$ 이다. 다음에 $`(0,0,0)[0]=\varnothing`$ 의 평가값은 $`0`$ 가 된다.
한도에는 마지막 등호 검사도 포함되므로 $`F_1(0,S)=F_2(0,S)=\bot`$, $`F_3(0,S)=\varnothing`$ 이다.
