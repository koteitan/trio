[← Back](../README.md) | [Chinese (Simplified)](OmegaBundle-zh-Hans.md) | [Chinese (Traditional)](OmegaBundle-zh-Hant.md) | [English](OmegaBundle.md) | [Japanese](OmegaBundle-ja.md) | [Korean](OmegaBundle-ko.md)

# A(w+1) 이하에서 기본열을 한 단계 더 따라가기

[원래 사상과 두 단계까지의 변환](Index-ko.md) | [증명된 구간](Grove-ko.md) | [변환 함수](OmegaBundleConvert.lean) | [원래 사상의 순위에 남은 조건](OmegaBundleSup.lean)

w는 omega, W = psi_w(0), W_i = psi_i(0), U(x) = psi_w(x)라 하자.
A(b) = psi_0(W_b)라 놓는다. T(b,n)은 A(b+1)의 제n기본열 항이며
T(w,n) = psi_0(U^(n+1)(0))이다. U의 위첨자는 반복 횟수를 나타낸다.
대괄호는 제0항부터 시작하는 googology-lean의 기본열을 나타낸다.

## 사용법

```lean
import Inverse.OmegaBundleChecked
open Googology.Notation.ExBuchholz
open Ytosk.Inverse.Index.NextLayer.Deeper

#eval convert? (Input.term ⟨0,0,2⟩).1
-- some [(0,0,0),(1,1,1),(2,1,0),(2,1,0),(1,1,1)]
#eval convert? Term.tw
-- some [(0,0,0),(1,0,0)]
#eval convert? Term.tW
-- none
```

입력은 Term이다. Input.term ⟨n,i,j⟩는 예시용으로 T(w,n+2)[i][j]를 만든다.
[decode](OmegaBundleDecode.lean) 는 항에서 U의 반복 횟수, 첨자, 기본열 번호를 복원한다.
복원한 수로 입력을 다시 만들어 원래 항과 일치하는 경우에만 채택한다.

[accepted_iff](OmegaBundleConvert.lean) 에 따르면 정확히 다음 중 하나를 만족하는 가산 표준항을 변환할 수 있다.
앞 변환을 g, 이번 변환을 h라 쓴다.

- g로 변환할 수 있다.
- [Grove의 상단 c](Grove-ko.md) 이하이다.
- g로 변환할 수 있고 A(w+1) 이하인 어떤 항의 기본열 항이다.

extends_old는 g의 출력이 모두 보존됨을 보인다.
[original_goal](OmegaBundleChecked.lean) 는 양의 첨자에서 원래 exbToTrio와의 일치를 보인다.
A(0)에는 기존의 보정을 쓴다.
Pair.val은 ytosk의 Val과의 일치, Pair.reach는 한 번 이상 전개로 도달하는 관계의 보존과 반영,
Pair.compare_rank는 순위의 대소 관계 일치를 보인다.

## 공종성이 성립하는 범위

[cofinal_iff](OmegaBundleChecked.lean) 와 [Pair.closed_iff](OmegaBundleCofinal.lean) 에 의해
h로 변환할 수 있는 항 a에 대해 다음 셋은 동치다.

1. a가 [한 단계까지의 변환 f](Index-ko.md)의 정의역에 속하거나 c 이하이거나 g로 변환할 수 있으면서 A(w+1) 이하이다.
2. a의 모든 기본열 항을 h로 변환할 수 있다.
3. h(a)의 모든 전개 결과 M에 대해 a의 기본열 항 b가 있어 h(b)에서 0번 이상 전개하여 M에 도달할 수 있다.

특히 T(w,n+2)[i][j]에서 이 조건이 성립하는 것은 i = 0이면 j가 0 또는 1, i > 0이면 j = 0인 경우에 한한다(fresh_iff).
T(w,2)[0][2]는 h로 변환할 수 있지만 조건 3은 성립하지 않는다. 이 지점에서 [Pair.missing](OmegaBundleCofinal.lean) 는 h의 상에 들어가지 않는 전개 결과의 존재도 보인다.

## 제0기본열 항의 처리

[GroveIndex](GroveIndex.lean) 에서 g의 출력 중 다음 두 행렬 사이에 있는 것이 없음을 증명했다.
작은 쪽은 T(w,1)의 상이고 큰 쪽은 T(w,2)[0]의 상이다.

    000 111 210 111
    000 111 210 300

B(n)을 000 111 뒤에 깊이 2부터 n+1까지의 (d,1,0)을 순서대로 나열한 행렬이라 하자. B(0)은 000 111이다.
H(n)은 B(n) 뒤에 (n+2,1,0)과 (n+3,0,0)을 붙인 행렬이며 T(w,n+2)[0]의 상이다.
D(n,k)는 H(n)의 제k전개이며 BM4에서는 복사 횟수 k+1을 쓴다.
I(n,k) = h(T(w,n+2)[0][k])라 놓는다.

| 행렬 | B(n) 뒤를 잇는 열 | U를 n+1번 적용하고 psi_0로 감싸기 전의 인수 |
|---|---|---|
| D(n,k) | (n+2,1,0)을 k+1개 | W*k + W_1 |
| I(n,k+1) | (n+2,1,0)을 k+1개와 111 | W*(k+1) |

I(n,0)은 T(w,n)의 상이다.
[OmegaBundleSteps](OmegaBundleSteps.lean) 에서 양쪽의 전개식을,
[OmegaBundleSearch](OmegaBundleSearch.lean) 에서 다음 엄격한 순서를 보였다.

    I(n,k) < D(n,k) < I(n,k+1)

여기서 < 는 왼쪽 행렬로 오른쪽 행렬에서 한 번 이상 전개하여 도달할 수 있음을 나타낸다.
[Joined.closed](OmegaBundleClosed.lean) 는 이 결과와 양의 번호에 대한 결과를 결합하여 A(w+1) 이하인 g의 모든 입력에서 양쪽의 어느 전개 결과에 대해서도 접두사 탐색이 성공함을 보인다.

## 순위 일치에 남은 조건

[OmegaBundleRank](OmegaBundleRank.lean) 의 rank_iff는 h 전역의 순위 보존이 다음 두 집단에서의 순위 보존과 동치임을 보인다.

- b > w인 T(b,n+1)[i]의 상.
- T(w,n+2)[i][j]의 상 중 i = 0이면 j >= 2, i > 0이면 j >= 1인 것.

[OmegaBundleSup](OmegaBundleSup.lean) 의 original_iff는 원래 exbToTrio의 모든 양의 첨자에서의 순위 보존에 대해 다른 필요충분조건을 준다.
각 b에 대해 다음 항의 수열 u와 대응하는 행렬의 수열 f를 택한다.

| b | u(n) | f(n) |
|---|---|---|
| w | psi_0(U^(n+1)(W*2)) | B(n) 뒤에 (n+2,1,0)을 2개와 111 |
| w 초과 epsilon_0 미만 | T(b,n+1)[0] | g(u(n)) |

P(n)을 u(n)의 순위, Q(n)을 f(n)의 순위라 하면 필요충분조건은 모든 b에서 다음 두 가지가 모두 성립하는 것이다.

    모든 i에 대해 어떤 j에서 Q(i) <= P(j)
    모든 i에 대해 어떤 j에서 P(i) <= Q(j)

이는 A(b+1)의 순위가 sup_n (P(n)+1), 그 상의 순위가 sup_n (Q(n)+1)이라는 사실에서 따른다.
각 n에서의 P(n) = Q(n)을 가정할 필요는 없다. 두 부등식을 모든 b에서 보이는 것은 미해결이다.
