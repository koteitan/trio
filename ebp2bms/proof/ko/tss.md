[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/tss.md) | [Chinese (Traditional)](../zh-Hant/tss.md) | [English](../en/tss.md) | [Japanese](../ja/tss.md) | [Korean](../ko/tss.md)

# 트리오 수열 체계의 정의

[개요](../../README-ko.md) · [확장 부흐홀츠 ψ](psi.md) · [번역 사상](translation.md) · [주요 정리 목록](../../README-ko.md#주요-정리)

트리오 수열 체계는 BashicuHyudora의 바시쿠 행렬 체계 제 $`4`$ 판(BM4)을 세 행으로 제한한 것이다.
부모와 전개에 관한 식은 Koteitan의 「[바시쿠 행렬의 수학적 정의](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義)」를 따른다. 여기서는 복사 횟수 자체를 $`n`$ 으로 두고 $`n=0`$ 도 허용한다.

자연수 세 개로 이루어진 순서삼중쌍을 열로 삼고 그 유한 수열을 $`M=C_0\cdots C_{\ell-1}`$ 이라 한다.
$`C_i=(a_{0i},a_{1i},a_{2i})`$ 로 쓴다. 열 번호와 행 번호는 $`0`$ 부터 시작한다. 빈 행렬은 $`\varnothing`$ 로 쓴다.

## 부모와 조상

열 $`i`$ 의 제 $`r`$ 행의 부모 $`P_r(i)`$ 를 다음과 같이 정의한다.

- $`r=0`$ 이면 $`i-1,i-2,\ldots,0`$ 순서로 조사하여 처음으로 $`a_{0j}\lt a_{0i}`$ 이 되는 열 $`j`$ 를 $`P_0(i)`$ 라 한다.
- $`r\gt 0`$ 이면 $`P_{r-1}(i),P_{r-1}^2(i),\ldots`$ 순서로 조사하여 처음으로 $`a_{rj}\lt a_{ri}`$ 이 되는 열 $`j`$ 를 $`P_r(i)`$ 라 한다.
- 그런 열이 없다면 $`P_r(i)=\bot`$ 으로 둔다. $`\bot`$ 에 도달하면 탐색을 마친다.

$`j=P_r^k(i)`$ 인 $`k\geq 0`$ 가 존재할 때 $`j\preceq_r i`$ 로 쓴다. 특히 $`i\preceq_r i`$ 이다.

## 전개

복사 횟수를 $`n\in\mathbb N`$ 이라 하자. 구간 $`[p,q)`$ 의 열을 나열한 행렬을 $`M[p:q]`$, 행렬의 연결을 $`\mathbin{\frown}`$ 로 쓴다.

- $`M=\varnothing`$ 이면 멈춘다.
- $`M\ne\varnothing`$ 일 때 $`x=\ell-1`$ 라 놓는다.
  - $`C_x=(0,0,0)`$ 이면 $`M[n]=M[0:x]`$ 이다.
  - $`C_x\ne(0,0,0)`$ 이면 $`t=\max\{r\mid a_{rx}\gt 0\}`$, $`p=P_t(x)`$ 라 놓는다.
    - $`p=\bot`$ 이면 $`M[n]=M[0:x]`$ 이다.
    - $`p\ne\bot`$ 이면 $`M[p:x]`$ 를 $`n`$ 번 복사한다. 제 $`k`$ 복사본 $`B_k`$ 에서 열 $`i`$ 에 대응하는 제 $`r`$ 행의 성분 $`b_{ri}^{(k)}`$ 을 $`p\leq i\lt x`$, $`0\leq k\lt n`$ 에 대해 다음과 같이 정의한다.
      - $`r\lt t`$ 이고 $`p\preceq_r i`$ 이면 $`b_{ri}^{(k)}=a_{ri}+k(a_{rx}-a_{rp})`$ 이다.
      - 그 외에는 $`b_{ri}^{(k)}=a_{ri}`$ 이다.
      - $`M[n]=M[0:p]\mathbin{\frown}B_0\mathbin{\frown}\cdots\mathbin{\frown}B_{n-1}`$ 이다. 특히 $`M[0]=M[0:p]`$ 이다.

예를 들어 $`M=(0,0,0)(1,1,1)`$ 일 때 $`t=2`$, $`p=0`$ 이다.
따라서 $`M[3]=(0,0,0)(1,1,0)(2,2,0)`$ 이다.

## 표준 트리오 수열

끝점을 $`S=(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0)`$ 로 둔다. 이 끝점을 $`\mathrm{SRO}`$ 로도 쓴다.
표준 트리오 수열의 집합 $`\mathcal S`$ 를 다음 조건을 만족하는 최소 집합으로 정의한다.

- $`S\in\mathcal S`$.
- $`M\in\mathcal S`$ 이고 $`M\ne\varnothing`$ 이면 모든 $`n\in\mathbb N`$ 에 대해 $`M[n]\in\mathcal S`$ 이다.

번역의 공역을 $`\mathcal M=\mathcal S\setminus\{S\}`$ 이라 하자. $`S[0]=(0,0,0)`$ 이므로 $`\varnothing\in\mathcal M`$ 이다.
행렬의 순서 $`\lt _{\mathrm{lex}}`$ 는 열을 제 $`0`$ 행, 제 $`1`$ 행, 제 $`2`$ 행 순으로 비교하고 열끼리는 왼쪽부터 비교하는 사전식 순서다. 진접두사는 원래 행렬보다 작다.
