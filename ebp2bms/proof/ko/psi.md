[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/psi.md) | [Chinese (Traditional)](../zh-Hant/psi.md) | [English](../en/psi.md) | [Japanese](../ja/psi.md) | [Korean](../ko/psi.md)

# 확장 부흐홀츠 ψ에 수반되는 서수 표기법의 정의

[개요](../../README-ko.md) · [트리오 수열 체계](tss.md) · [번역 사상](translation.md) · [주요 정리 목록](../../README-ko.md#주요-정리)

서수 위의 붕괴 함수 $`\psi_v(\alpha)`$ 는 Denis Maksudov가 확장한 것을 사용한다.
항·순서·표준형·기본열은 P進大好きbot의 「[확장 Buchholz OCF에 수반되는 서수 표기법](https://googology.fandom.com/ja/wiki/ユーザーブログ:P進大好きbot/拡張Buchholz_OCFに伴う順序数表記)」을 따른다.
원문에서의 $`()`$ 를 $`0`$ 로, $`\langle A,B\rangle`$ 를 $`\psi_A(B)`$ 로, $`(X_1,\ldots,X_m)`$ 를 $`X_1+\cdots+X_m`$ 로 쓴다.

## 붕괴 함수

$`\Omega_0=1`$ 라 하고 $`v\gt 0`$ 일 때 $`\Omega_v`$ 를 크기가 $`\aleph_v`$ 인 최소 서수로 정의한다.
서수 $`\alpha`$ 에 대한 초한 재귀로 다음 조건을 만족하는 최소 집합을 $`C_v(\alpha)`$ 라 정의한다.

- $`\xi\lt \Omega_v`$ 이면 $`\xi\in C_v(\alpha)`$ 이다.
- $`\xi,\eta\in C_v(\alpha)`$ 이면 $`\xi+\eta\in C_v(\alpha)`$ 이다.
- $`u,\xi\in C_v(\alpha)`$ 이고 $`\xi\lt \alpha`$ 이면 $`\psi_u(\xi)\in C_v(\alpha)`$ 이다.

이때 $`\psi_v(\alpha)=\min\{\gamma\mid\gamma\notin C_v(\alpha)\}`$ 라 정의한다. 첨자 $`u`$ 도 폐포 안에서 생성한다.

## 항과 순서

항의 집합 $`T`$ 와 주항의 집합 $`P`$ 를 다음과 같이 귀납적으로 정의한다.

- $`0\in T`$.
- $`A,B\in T`$ 이면 $`\psi_A(B)\in P`$ 이다.
- $`m\geq 1`$ 이고 $`X_1,\ldots,X_m\in P`$ 이면 $`X_1+\cdots+X_m\in T`$ 이다.

빈 합을 $`0`$ 이라 한다. $`\underline 0=0`$, $`1=\psi_0(0)`$, $`\omega=\psi_0(1)`$, $`\Omega_A=\psi_A(0)`$ 로 줄여 쓰고 $`1`$ 을 $`n`$ 개 나열한 항을 $`\underline n`$ 으로 쓴다.
항 $`X`$ 가 나타내는 서수 $`\lVert X\rVert`$ 를 다음과 같이 정의한다.

- $`\lVert 0\rVert=0`$.
- $`X=\psi_A(B)+R`$ 이면 $`\lVert X\rVert=\psi_{\lVert A\rVert}(\lVert B\rVert)+\lVert R\rVert`$ 이다.

$`X,Y\in T`$ 에 대해 $`X\lt Y`$ 를 재귀적으로 정의한다.

- $`X=0`$ 이면 $`X\lt Y\iff Y\ne 0`$ 이다.
- $`X\ne 0`$ 이고 $`Y=0`$ 이면 $`X\lt Y`$ 는 거짓이다.
- $`X=\psi_A(B)+R`$ 이고 $`Y=\psi_C(D)+S`$ 이라 하자.
  - $`A\ne C`$ 이면 $`X\lt Y\iff A\lt C`$ 이다.
  - $`A=C`$ 이고 $`B\ne D`$ 이면 $`X\lt Y\iff B\lt D`$ 이다.
  - $`A=C`$ 이고 $`B=D`$ 이면 $`X\lt Y\iff R\lt S`$ 이다.

## 표준형

$`U,X\in T`$ 에 대해 성분의 집합 $`G_U(X)`$ 를 재귀적으로 정의한다.

- $`X=0`$ 이면 $`G_U(X)=\varnothing`$ 이다.
- $`X=\psi_A(B)+R`$ 라 하자.
  - $`A\lt U`$ 이면 $`G_U(X)=G_U(R)`$ 이다.
  - $`U\leq A`$ 이면 $`G_U(X)=\{B\}\cup G_U(B)\cup G_U(A)\cup G_U(R)`$ 이다.

표준항의 집합 $`\mathrm{OT}`$ 를 다음과 같이 정의한다.

- $`0\in\mathrm{OT}`$.
- 주항 $`\psi_A(B)`$ 가 표준항일 필요충분조건은 $`A,B\in\mathrm{OT}`$ 이고 $`\forall Z\in G_A(B),\ Z\lt B`$ 인 것이다.
- 주항의 합 $`X_1+\cdots+X_m`$ 가 표준항일 필요충분조건은 모든 $`X_i`$ 가 표준항이고 $`X_1\geq\cdots\geq X_m`$ 인 것이다.

번역할 항 전체를 $`\mathcal P=\{X\in\mathrm{OT}\mid X\lt \Omega_1\}`$ 라 한다. 예를 들어 $`\Omega_1`$ 은 인수에 나타날 수 있지만 $`\Omega_1`$ 자체는 $`\mathcal P`$ 에 속하지 않는다.

## 기본열

$`X,Y\in T`$ 에 대해 $`\mathrm{dom}(X)`$ 과 $`X[Y]`$ 를 다음과 같이 정의한다.
아래에서는 $`d(X)=\mathrm{dom}(X)`$ 로 줄여 쓴다. 합 기호는 항의 수열을 이어 붙임을 나타낸다.

- $`X=0`$ 이면 $`d(X)=0`$, $`X[Y]=0`$ 이다.
- $`X=Q+R`$, $`Q\in P`$, $`R\ne 0`$ 이면 $`d(X)=d(R)`$, $`X[Y]=Q+R[Y]`$ 이다.
- $`X=\psi_A(B)`$ 라 하자.
  - $`d(B)=0`$ 라 하자.
    - $`d(A)=0`$ 이면 $`d(X)=X`$, $`X[Y]=0`$ 이다.
    - $`d(A)=1`$ 이면 $`d(X)=X`$, $`X[Y]=Y`$ 이다.
    - $`d(A)\notin\{0,1\}`$ 이면 $`d(X)=d(A)`$, $`X[Y]=\psi_{A[Y]}(0)`$ 이다.
  - $`d(B)=1`$ 이면 $`d(X)=\omega`$ 라 하자.
    - $`Y=\underline n`$ 이면 $`X[Y]=\underbrace{\psi_A(B[0])+\cdots+\psi_A(B[0])}_{n\text{ 개}}`$.
    - 그 외에는 $`X[Y]=0`$ 이다.
  - $`d(B)=\omega`$ 이면 $`d(X)=\omega`$, $`X[Y]=\psi_A(B[Y])`$ 이다.
  - $`d(B)\notin\{0,1,\omega\}`$ 라 하자.
    - $`d(B)\lt X`$ 이면 $`d(X)=d(B)`$, $`X[Y]=\psi_A(B[Y])`$ 이다.
    - $`X\leq d(B)`$ 이면 $`d(X)=\omega`$ 라 하자. $`d(B)`$ 의 첫 주항의 첨자를 $`Z`$ 로 놓고 $`U=Z[0]`$ 라 하자.
      - $`W_0=\psi_U(0)`$, $`W_{n+1}=\psi_U(B[W_n])`$ 로 정의한다.
      - $`Y=\underline n`$ 이면 $`X[Y]=\psi_A(B[W_n])`$ 이다.
      - 그 외에는 $`X[Y]=\psi_A(B[W_0])`$ 이다.

$`X\in\mathcal P`$ 를 자연수 $`n`$ 으로 전개한 것을 $`X[n]`$ 으로 쓴다. $`0`$ 에서는 멈춘다.

- $`d(X)=1`$ 이면 임의의 $`n`$ 에 대해 $`X[n]=X[\underline 0]`$ 이다.
- $`d(X)=\omega`$ 이면 $`X[n]=X[\underline n]`$ 이다.

예를 들어 $`\omega[n]=\underline n`$, $`(\omega+1)[n]=\omega`$ 이다.
