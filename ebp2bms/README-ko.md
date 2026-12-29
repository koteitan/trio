[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 확장 부흐홀츠 ψ에서 트리오 수열 체계의 종료성으로 이어지는 번역 사상

[과제와 성과](../README-ko.md) · [변환 사상 정의의 변천](history-ko.md) · [주요 정리](#주요-정리) · [대응표](sheet/0/README.md) · [계산 예시](python/README-ko.md) · [참고 문헌](#참고-문헌)

[hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms) 의 `BMSMatrixAnalysis` 메서드 [`finalOrdinal(true)`](https://github.com/hemisemidemipresent/bms/blob/3a36161111bd835a7dcfbf8321826a79d939387c/src/lib/BMSMatrixAnalysis.js#L170-L179) 를 바탕으로 SRO 미만의 표준 트리오 수열 $`M`$ 을 확장 부흐홀츠 ψ의 가산 표준항 $`E(M)`$ 으로 번역하는 평가 사상을 정의했다.
여기서는 [계산의 각 단계에서 표준화](history-ko.md#표준화-시점)하도록 수정하고 이 평가 사상의 타당성을 Lean으로 형식 증명했다.
또한 가산 표준항 $`X`$ 를 표준 트리오 수열 $`F(X)`$ 로 번역하는 역함수를 정의하고 [두 사상이 서로의 역함수임](proof/ko/equivalence.md)을 증명했다.

다음은 대응의 예다. 각 열의 세 성분은 행 번호 순서로 적었다.

| $`X`$ | $`F(X)`$ |
|---|---|
| $`0`$ | $`\varnothing`$ |
| $`1`$ | $`(0,0,0)`$ |
| $`2`$ | $`(0,0,0)(0,0,0)`$ |
| $`\omega`$ | $`(0,0,0)(1,0,0)`$ |
| $`\varepsilon_0=\psi_0(\Omega_1)`$ | $`(0,0,0)(1,1,0)`$ |
| $`\psi_0(\Omega_\omega)`$ | $`(0,0,0)(1,1,1)`$ |

전개할 때마다 $`E(M)`$ 은 엄밀히 감소한다. 또한 $`F(X)`$ 에서 전개하여 정해지는 순위는 $`X`$ 가 나타내는 서수 자체와 일치한다.

## 확장 부흐홀츠 ψ에 수반되는 서수 표기법의 정의

모든 서수의 모임을 $`\mathrm{Ord}`$, 모든 항의 집합을 $`T`$, $`\Omega_1`$ 미만인 모든 표준항의 집합을 $`\mathcal P`$ 라 한다.

```math
\begin{array}{lrcl}
\text{붕괴 함수} & \psi\colon \mathrm{Ord}\times\mathrm{Ord} & \to & \mathrm{Ord} \cr
 & (v,\alpha) & \mapsto & \psi_v(\alpha) \cr
 & & & \cr
\text{서숫값} & \lVert\,\cdot\,\rVert\colon T & \to & \mathrm{Ord} \cr
 & X & \mapsto & \lVert X\rVert \cr
 & & & \cr
\text{기본열의 정의역} & \mathrm{dom}\colon T & \to & T \cr
 & X & \mapsto & \mathrm{dom}(X) \cr
 & & & \cr
\text{기본열} & [\,]\colon T\times T & \to & T \cr
 & (X,Y) & \mapsto & X[Y] \cr
 & & & \cr
\text{자연수에 따른 전개} & [\,]\colon (\mathcal P\setminus\{0\})\times\mathbb N & \to & \mathcal P \cr
 & (X,n) & \mapsto & X[n]
\end{array}
```

[붕괴 함수·항·순서·표준형·기본열의 정의](proof/ko/psi.md)

## 트리오 수열 체계의 정의

모든 트리오 수열의 집합을 $`\mathcal T`$ 라 한다. 부모를 구할 때는 $`\ell`$ 개의 열로 된 행렬 $`M`$ 을 고정하고 열 번호의 집합을 $`I_M=\{i\in\mathbb N\mid i\lt \ell\}`$ 이라 한다.
부모가 없음을 $`\bot`$ 로 나타낸다. 전개 시 복사 횟수 $`n`$ 은 $`0`$ 일 수도 있다.

```math
\begin{array}{lrcl}
\text{부모} & P_M\colon \{0,1,2\}\times I_M & \to & I_M\cup\{\bot\} \cr
 & (r,i) & \mapsto & P_r(i) \cr
 & & & \cr
\text{전개} & [\,]\colon (\mathcal T\setminus\{\varnothing\})\times\mathbb N & \to & \mathcal T \cr
 & (M,n) & \mapsto & M[n]
\end{array}
```

[부모·조상·전개·표준 트리오 수열의 정의](proof/ko/tss.md)

## 번역 사상의 정의

[표준 트리오 수열](proof/ko/tss.md#표준-트리오-수열)의 집합 $`\mathcal S`$ 에서 끝점 $`S`$ 를 제외한 집합을 $`\mathcal M=\mathcal S\setminus\{S\}`$ 이라 한다.
번역은 $`F`$, 평가는 $`E`$ 로 쓴다.

```math
\begin{array}{lrcl}
\text{번역 사상} & F\colon \mathcal P & \to & \mathcal M \cr
 & X & \mapsto & F(X) \cr
 & & & \cr
\text{평가 사상} & E\colon \mathcal M & \to & \mathcal P \cr
 & M & \mapsto & E(M)
\end{array}
```

[번역 사상과 평가의 정의](proof/ko/translation.md)

### 지금까지의 경과

2020년 Ytosk는 Fandom 글에서 SRO 미만의 표준 트리오 수열로부터 확장 부흐홀츠 $`\psi`$ 항을 구하는 방법을 제안했다.
2024년 Ytosk는 Miro의 ‘BMS analysis’ 보드(비공개)에서 정의를 발전시켜 각 열의 첨자와 값을 재귀적으로 구하는 절차를 순서도로 정리했다.
2026년 hemisemidemipresent는 각 열의 첨자와 값의 계산 과정을 시각화한 JavaScript 구현을 공개했다.

이 연구에서는 JavaScript 구현을 바탕으로 계산의 각 단계에서 항을 표준화하는 평가 사상 $`E`$ 를 정의했다.
또한 주어진 항 $`X`$ 에 대해 $`E(M)=X`$ 인 행렬 $`M`$ 을 찾는 번역 사상 $`F`$ 를 구성하고 둘이 서로의 역함수임을 증명했다.

[변환 사상 정의의 변천과 자료별 비교](history-ko.md)

## 증명

한 번의 전개를 $`\to`$, 한 번 이상의 유한 번 전개를 $`\to^+`$, 0번 이상의 유한 번 전개를 $`\to^*`$ 로 쓴다.
아래에서는 $`X,Y\in\mathcal P`$, $`M,N\in\mathcal M`$ 이라 한다.

### 주요 정리

| 정리와 증명 | 명제 |
|---|---|
| [평가의 감소성과 공종성](proof/ko/complete.md) | $`M\ne\varnothing`$ 이면 $`E(M[n])\lt E(M)`$ 이다. 임의의 $`X\lt E(M)`$ 에 대해 어떤 $`n`$ 에서 $`X\leq E(M[n])`$ 이다. |
| [탐색의 종료성과 정확성](proof/ko/graph.md) | $`F(X)`$ 를 유한 번의 연산으로 구할 수 있으며 $`F(X)=M\iff E(M)=X`$ 이다. |
| [전단사](proof/ko/equivalence.md) | $`E(F(X))=X`$ 이고 $`F(E(M))=M`$ 이다. |
| [상의 특성화](proof/ko/image.md) | 모든 세 행 행렬 가운데 $`F(\mathcal P)=\mathcal S\setminus\{S\}`$ 이다. |
| [순서의 일치](proof/ko/order.md) | $`X\lt Y\iff F(X)\lt _{\mathrm{lex}}F(Y)`$. |
| [유한 번의 전개에 의한 도달 관계](proof/ko/reach.md) | $`X\to^+Y\iff F(X)\to^+F(Y)`$. |
| [양방향 공종성](proof/ko/cofinal.md) | $`F(X)\to N`$ 이면 어떤 $`Y`$ 에 대해 $`X\to Y`$ 이고 $`F(Y)\to^*N`$ 이다. 역방향도 성립한다. |
| [순위의 일치](proof/ko/rank.md) | $`\mathrm{rk}(F(X))=\mathrm{rk}(X)=\lVert X\rVert`$. |
| [한 단계의 보존과 가환성에 대한 반례](proof/ko/not_one_step.md) | 어느 방향에서도 한 단계가 항상 한 단계로 옮겨지는 것은 아니다. |
| [표준 트리오 수열의 종료성](proof/ko/termination.md) | $`S`$ 에서 시작해도 전개를 무한히 계속할 수 없다. |

마지막 종료성 증명은 이미 알려진 정초성을 이용한다. [구성적 증명 과제](../README-ko.md#종료성에-대한-구성적-증명)는 아직 미완성이다.

## lean

### 공리와 전제

주요 정리가 의존하는 공리는 `propext`, `Classical.choice`, `Quot.sound` 의 세 가지다.
[googology-lean](https://github.com/koteitan/googology-lean) 에서 증명한 세 행 행렬과 가산 표준항의 정초성, 기본열의 공종성, 항의 순위와 서숫값의 일치를 이용한다.
[평가의 감소성과 공종성](lean/Inverse/Correspondence.lean#L14-L18)은 증명되었으므로 추가 가정이 필요 없다.

증명 대상은 [각 단계에서 표준화하는 평가 관계](../Ytosk/lean/Ytosk/Val.lean#L37-L70)이다.
[ytosk의 원문](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO)에 있는 최소성 조건과의 동치성 및 Python 프로그램 전체의 정확성은 증명 범위에 포함되지 않는다.

### Lean 코드

[Lean 코드와 정리 목록](lean/README-ko.md)

### 빌드 방법

Lean에 포함된 Lake를 사용한다. [lean-toolchain](lean/lean-toolchain) 에서 지정한 Lean 버전은 `v4.30.0` 이다.

[의존성 설정](lean/lakefile.toml)에 맞춰 [googology-lean](https://github.com/koteitan/googology-lean) 를 `trio/` 와 같은 상위 디렉터리 아래에 `googology-lean-main/` 라는 이름으로 둔다.
아직 받지 않았다면 `trio/` 에서 다음 명령을 실행한다.

```sh
git clone https://github.com/koteitan/googology-lean.git ../googology-lean-main
```

`trio/` 에서 다음과 같이 [주요 정리](lean/Inverse/Correspondence.lean)와 이에 필요한 모듈을 빌드한다.

```sh
cd ebp2bms/lean
lake build Inverse.Correspondence
```

라이브러리 전체를 빌드하려면 같은 `ebp2bms/lean/` 에서 `lake build` 를 실행한다.

## Python 코드

[Python 구현 사용법](python/README-ko.md)

## 참고 문헌

### 정의와 번역 사상의 출처

| 저자·자료 | 이 글에서 참조한 내용 |
|---|---|
| Googology Wiki, [Extended Buchholz's function](https://googology.miraheze.org/wiki/Extended_Buchholz%27s_function) | Denis Maksudov의 확장. 폐포 $`C_v(\alpha)`$ 와 붕괴 함수 $`\psi_v(\alpha)`$ 의 정의. |
| P進大好きbot 「[확장 Buchholz OCF에 수반되는 서수 표기법](https://googology.fandom.com/ja/wiki/ユーザーブログ:P進大好きbot/拡張Buchholz_OCFに伴う順序数表記)」, 거대수 연구 Wiki, 2018년 6월 9일 | 항과 그 순서, 서숫값, 표준형, $`\mathrm{dom}(X)`$ 과 기본열 $`X[Y]`$. |
| BashicuHyudora 「[BASIC 언어로 정리한 거대수](https://googology.fandom.com/ja/wiki/ユーザーブログ:BashicuHyudora/BASIC言語による巨大数のまとめ?oldid=15603)」, 거대수 연구 Wiki | 바시쿠 행렬 체계의 전개 규칙 BM4의 원전. |
| Koteitan 「[바시쿠 행렬의 수학적 정의](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義)」, 거대수 연구 Wiki, 2018년 9월 22일 | 부모, 복사할 구간, 상승량, 상승 행렬. 세 행인 경우를 이 글의 트리오 수열 전개에 사용했다. |
| Ytosk, [Algorithm that changes BMS matrices into ordinals up to SRO](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO), Googology Wiki, 2020년 9월 6일 | 끝점 $`S`$ 와 각 열의 첨자·값으로부터 행렬을 평가하는 방법. |
| Ytosk, Miro ‘BMS analysis’ 보드의 순서도(비공개), 2024년 6월 3일 | 각 열의 업그레이드 대상, 첨자, 값을 재귀적으로 구하는 절차. |
| [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms), [2026년 5월 19일 버전](https://github.com/hemisemidemipresent/bms/tree/3a36161111bd835a7dcfbf8321826a79d939387c) | 평가 사상 $`E`$ 의 바탕이 된 JavaScript 구현. `finalOrdinal(true)` 는 영열의 값을 순서대로 더한 뒤 마지막에 합을 표준화한다. |

### 증명에 참고한 논문과 강의록

- W. Buchholz, [A new system of proof-theoretic ordinal functions](https://epub.ub.uni-muenchen.de/3841/), *Annals of Pure and Applied Logic* **32** (1986), 195–207. 3절의 보조정리 3.2–3.6을 이용해 기본열의 전개 결과가 표준항임을 증명했다. 확장판에서는 첨자 자체의 성분도 조사한다.
- T. Arai, [Wellfoundedness proof with the maximal distinguished set](https://arxiv.org/abs/2211.08619), 2022. 가장 큰 구별 집합으로 표준항의 정초성을 보이는 방법을 참고했다.
- T. Arai, [Lectures on Ordinal Analysis](https://arxiv.org/abs/2304.00246), 2023. 3절의 폐포와 귀납법을 확장 부흐홀츠의 항에 적용했다. [정초성의 증명](../Ytosk/wf.md)에 보조정리의 대응을 적었다.
- T. J. Carlson, [Elementary patterns of resemblance](https://www.sciencedirect.com/science/article/pii/S0168007200000403), *Annals of Pure and Applied Logic* **108** (2001), 19–77. 이 글에서 이용한 행렬의 정초성 증명에서 각 열에 붙이는 서수 사이의 관계가 이 논문에 기초한다.

### 사용한 형식화와 구현

- [koteitan/bms-elem-pattern](https://github.com/koteitan/bms-elem-pattern) 은 Carlson의 초등 부분구조 관계를 이용한 바시쿠 행렬 체계의 종료성 증명이다. [세 행인 경우의 해설](https://github.com/koteitan/bms-elem-pattern/blob/main/proof/tss/README.md)도 참조하라.
- [koteitan/googology-lean](https://github.com/koteitan/googology-lean) 에서 [가산 표준항의 기본열·공종성·순위](https://github.com/koteitan/googology-lean/blob/main/Googology/Notation/ExBuchholz/README-ja.md) 및 앞의 종료성 증명을 [임의의 행렬로 확장한 결과](https://github.com/koteitan/googology-lean/blob/main/Googology/Notation/BMS/Any.lean)를 이용했다.
- [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms) 는 Ytosk의 평가를 재귀식으로 계산할 때 참고한 JavaScript 구현이다.
