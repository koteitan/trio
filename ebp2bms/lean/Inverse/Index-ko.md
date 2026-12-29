[← Back](../README.md) | [Chinese (Simplified)](Index-zh-Hans.md) | [Chinese (Traditional)](Index-zh-Hant.md) | [English](Index.md) | [Japanese](Index-ja.md) | [Korean](Index-ko.md)

# googology-lean의 변환을 기본열의 각 항으로 확장하기

[첨자 omega+1의 구간 분할](OmegaPartition-ko.md) | [모든 전개 결과의 상계](Shield-ko.md) | [A(w+1) 이하에서 한 단계 더 진행](OmegaBundle-ko.md) | [순위의 증명](../../../rank.md) | [접두사 탐색](Locate-ko.md) | [이미 순위를 아는 구간](Fan-ko.md)

`W_b = psi_b(0)`, `A(b) = psi_0(W_b)` 로 쓴다. 첨자 b는 0 이상 epsilon_0 미만의 표준항이라 한다.

[원래 사상](https://github.com/koteitan/googology-lean/blob/main/Googology/Goals/TrioReach.lean)은 A(b)를 입력으로 받는다. 후속 첨자에서는 기본열 도중에 정의역을 벗어난다. 따라서 원래 정의역으로 제한한 공종성에 반례가 있다.

[IndexExtension.lean](IndexExtension.lean) 의 `Ytosk.Inverse.Index.Extension.convert?` 는 A(b)와 그 모든 기본열 항을 변환한다. 이를 f라 쓴다. 입력은 googology-lean의 Term이고 출력은 Option Mat이다. 범위 밖이면 none을 반환한다. 이 범위를 domain_iff와 convert_iff로 증명했다.

| 입력 | f의 출력 |
|---|---|
| 자연수 n | (000)을 n개 |
| A(0) = omega | (000)(100) |
| A(b), b > 0 | 원래 exbToTrio와 같은 행렬 |
| A(b+1)의 제n기본열 항 | towerMatrix b n |

A(0)에서만 원래 출력을 수정했다. 원래의 빈 행렬은 값이 0이므로 omega에 대응하지 않는다. [val_iff](IndexGoals.lean) 와 [run_iff](IndexTrace.lean) 는 원래 출력이 올바른 조건을 b > 0으로 특정한다.

## 증명한 성질

- [convert_val](IndexExtension.lean) 에 의해 성공 시 행렬은 표준형이며 ytosk의 Val은 입력과 같다.
- [reach와 compare_rank](IndexOrder.lean)에 의해 변환할 수 있는 임의의 두 항 사이에서 한 번 이상의 유한 전개로 도달하는 관계와 순위의 대소가 양방향으로 대응한다.
- [input과 cofinal_at](IndexCofinal.lean)에 의해 모든 A(b)에서 다음 두 조건이 성립한다.

```text
A(b) -> c       이면 f(A(b)) ->+ f(c)
f(A(b)) -> M    이면 어떤 c에 대해 A(b) -> c 이고 f(c) ->* M
```

화살표에는 googology-lean의 exbOT와 bmsAllL 2의 전개를 쓴다. +는 한 번 이상, *는 0번 이상을 나타낸다. 두 조건에서 rank_at이 순위 보존 귀납법의 한 단계를 증명한다. 전역의 Desc3나 EvalCof는 쓰지 않는다.

## 후속 첨자에서 일어나는 일

`T(b,n) = psi_0(psi_b^(n+1)(0))` 이라 하자. 이는 A(b+1)의 기본열 제n항이다.
행렬 쪽에서 f(A(b+1))의 제n전개를 D(n)이라 하자. 여기서 n은 0부터 세며 ytosk에서는 복사 횟수 n+1에 해당한다.

| b | 행렬의 순서 |
|---|---|
| 0 | f(T(0,n)) = D(n+1) |
| 후속 | f(T(b,n)) = D(n) |
| 양의 극한 | f(T(b,n)) < D(n) < f(T(b,n+1)) |

양의 극한인 경우 D(n)의 끝에 가로로 뻗는 열이 있다. 그 뒤에 A(b)의 마지막 덧셈 단위에서 첫 열을 뺀 부분을 한 번 더 놓으면 f(T(b,n+1))이 된다. [IndexReplay.lean](IndexReplay.lean) 는 이 복제를 BM4 전개로 구현할 수 있음을 보인다.

예를 들어 b = omega이면 다음 순서다.

```text
f(T(b,0))   (000)(111)
D(0)        (000)(111)(210)
f(T(b,1))   (000)(111)(210)(111)
D(1)        (000)(111)(210)(310)
```

[IndexPair.lean](IndexPair.lean) 는 복제된 표지 열이 맨 끝의 첨자를 정하고 부모의 합에 중복해서 들어가지 않음을 보인다. [tower_val](IndexTwin.lean) 는 모든 b와 n에 대해 다시 읽기를 증명한다. [tower_cofinal](IndexTower.lean) 에서는 임의의 D(k)에 대해 얼마든지 큰 n에서 f(T(b,n))으로부터 D(k)에 도달할 수 있다.

[interleave와 value_eq](IndexLocal.lean)는 모든 양의 첨자에서 원래 행렬의 전개 결과의 ytosk 값과 기본열이 서로 공종이며 입력의 순위가 ‘전개 결과의 값에 1을 더한 것들의 상한’과 같음을 보인다. 전개 결과 행렬의 순위와 ytosk 값의 일치는 별도로 증명해야 한다.

## 순위가 일치하는 범위

[IndexRank.lean](IndexRank.lean) 의 below는 변환 가능한 항 중 T(omega,1) 이하의 모든 항에 대해 순위의 일치와 접두사 탐색의 성공을 증명한다. 특히 유한 첨자의 탑은 모두 포함한다.

reduction에 의해 f의 정의역 전체에서의 순위 보존은 정확히 다음 두 집단에서의 순위 보존으로 귀착한다.

- T(omega,n)에서 n >= 2
- T(b,n)에서 omega < b < epsilon_0이고 n >= 1

n = 0이면 A(b) 자체다. 원래 양의 첨자의 순위는 googology-lean의 trioSource_rank_reduction에 의해 omega보다 큰 후속 첨자의 경우로 귀착된다. 거기서 [tower_rank](IndexTower.lean) 를 쓴다. 얼마든지 높은 탑에서 순위가 같으면 그 상한인 A(b+1)의 순위도 일치한다.

위 두 집단에 대한 증명과 임의의 가산 표준항에 대한 [접두사 탐색](Locate-ko.md)의 전역 증명이 남아 있다.

## omega를 첨자로 갖는 탑의 기본열

[omega_segment](OmegaDomain.lean) 는 f의 정의역에서 A(omega+1) 이하인 모든 입력에 대해 접두사 탐색이 f와 같은 행렬을 반환함을 증명한다. 나아가 입력마다 기본열의 각 항과 행렬의 각 전개 결과 모두에서 탐색이 성공한다. 이것이 [Closed](LocateClosed.lean) 이며 위의 도달과 공종성 두 조건을 포함한다.

T(omega,n+1)의 예를 자세히 살펴보자. U(x) = psi_omega(x)라 하면 기본열 제k항은 psi_0(U^(n+1)(W_k))이다. 행렬 쪽 전개에서는 다음과 같이 번호가 하나 어긋난다.

| T(omega,2)에서의 연산 | 행렬 | 대응하는 기본열 항 |
|---|---|---|
| 전개 전 | (000)(111)(210)(310)(111) | |
| 접두사 탐색으로 얻은 제0항의 상 | (000)(111)(210)(300) | 0 |
| bmsAllL 2의 제0전개 | (000)(111)(210)(310) | 1 |
| bmsAllL 2의 제1전개 | (000)(111)(210)(310)(110)(221)(320)(420) | 2 |

- [expand_top](OmegaTower.lean) 는 가로로 이어진 열 n+1개를 포함한 블록을 첫째 행과 둘째 행의 값을 1씩 늘려 복제함을 보인다.
- [eval_step](OmegaRead.lean) 와 [match_step](OmegaSteps.lean) 에 의해 k+1개 복사본을 만들면 마지막 복사본의 첨자가 k+1이 되고 전체 값은 제k+1기본열 항과 같아진다. [no_match](OmegaSteps.lean) 는 제k기본열 항과의 불일치를 보인다.
- [first_hit](OmegaHit.lean) 는 한 복사본의 마지막 열 (n+2,1,0)을 (n+2,0,0)으로 바꾸면 제0항이 됨을 보인다. 이로써 모든 자연수 k에 대해 [child](OmegaClosed.lean) 가 기본열 항의 행렬을 준다.
- [bound](OmegaPrefix.lean) 는 복사 도중의 모든 접두사 값이 완성 후의 값보다 작음을 보인다. 이를 이용하여 [positive와 closed](OmegaClosed.lean)가 남은 탐색을 보장한다.

[rank_at](OmegaSteps.lean) 에 의해 n을 고정했을 때 얼마든지 큰 복사 횟수에서 행렬의 순위와 값이 일치하면 T(omega,n+1)의 순위가 일치한다. 또한 그런 n을 얼마든지 크게 택할 수 있다면 successor_rank에 의해 A(omega+1)의 순위도 일치한다. 여기서 가정한 복사 후 행렬의 순위는 미증명이다.

## 한 번 더 전개하는 경우

T(omega,n+2)의 제k+1기본열 항을 S라 하자. n과 k는 임의의 자연수다. S의 제j기본열 항의 상을 C(j), S의 상의 bmsAllL 2에 의한 제j전개를 D(j)라 하자.

[second와 middle](OmegaWindow.lean)에서 다음을 증명했다.

- C(0)은 T(omega,n+2)의 제k기본열 항의 상과 같다.
- C(j+1)은 D(j+1)의 끝에 한 열만 더한 행렬이며 D(j+2)의 진접두사이다.
- 따라서 D(j+1) < C(j+1) < D(j+2)이다. 여기서 작은 행렬로는 큰 행렬에서 유한 번 전개하여 도달할 수 있다.

예를 들어 n = k = 0이면 S의 상은 (000)(111)(210)(310)이다.

| 행렬 | 열의 나열 |
|---|---|
| D(0) | (000)(111)(210) |
| D(1) | (000)(111)(210)(300)(411)(510) |
| C(1) | (000)(111)(210)(300)(411)(510)(600) |
| D(2) | (000)(111)(210)(300)(411)(510)(600)(711)(810) |

[between](OmegaActual.lean) 에서는 S의 제j항과 제j+1항 사이에 D(j+1)의 값이 들어감을 보였다. [trail_bound](OmegaTrail.lean) 는 D(j)의 모든 진접두사의 값이 D(j)보다 작음을 보인다. [second_hit와 sub_closed](OmegaSeek.lean)에 의해 모든 C(j)와 D(j)에서 접두사 탐색이 성공한다. D(j) 쪽은 그 행렬의 ytosk 값을 입력했을 때의 결과다.

[rank_of_cofinal](LocateRank.lean) 와 [sub_rank](OmegaRank.lean) 에 의해 얼마든지 큰 j에서 C(j+1)과 D(j+1) 중 적어도 하나의 행렬 순위와 값이 일치하면 S에서도 일치한다. j에 따라 어느 쪽을 쓸지 바꿔도 된다. 이 조건을 만족함을 보이는 일이 두 번째 단계의 순위 증명에 남아 있다.

## 확장한 정의역에서의 공종성의 한계

[search와 convert_run](IndexSearch.lean)은 b < epsilon_0의 전역에서 f가 행렬 M을 반환하면 접두사 탐색도 열 개수에 따른 한도에서 M을 반환함을 보인다. 또한 source_closed에 의해 A(b)의 기본열 항과 f(A(b))의 전개 결과를 모두 접두사 탐색으로 다룰 수 있다.

한편 공종성의 증인을 f의 정의역에서 고르는 경우에는 [cofinal_iff와 step_closed_iff](IndexGapDomain.lean)에 의해 다음 세 조건이 동치다.

1. 입력은 자연수 또는 A(b)이다.
2. 입력의 기본열 항이 모두 f의 정의역에 속한다.
3. f의 정의역에 한정한 공종성이 해당 입력에서 성립한다.

T(b,n+1)보다 작은 정의역의 항들에는 최대 원소 T(b,n)이 있다. 그런데 f(T(b,n+1))은 한 번의 전개로 f(T(b,n))보다 큰 행렬로 이동할 수 있다. 이 행렬에 도달할 증인은 정의역 안에 없다. escapes는 정의역을 벗어나는 기본열 항의 존재를, misses는 상에 속하지 않는 전개 결과의 존재를 보인다. 예를 들어 위에서 조사한 T(omega,2)에서는 그러한 항과 행렬도 접두사 탐색으로 처리할 수 있다.

[checked](IndexChecked.lean) 에 googology-lean의 TransGoals 형식으로 결과를 정리했다. 단사성은 증명했다. 한 단계 보존, 가환성, 전사성, 정의역으로 한정한 모든 점에서의 공종성에는 반례가 있다. 순위의 일치는 미해결이며 rank_goal_iff가 위 두 집단으로 귀착됨을 보인다.

## 후속 첨자의 탑의 기본열

[SuccReach.lean](SuccReach.lean) 의 child는 모든 b < epsilon_0 및 자연수 n, j에 대해 T(b+1,n+1)의 제j기본열 항의 원상 C(j)를 반환한다. D(j)는 T(b+1,n+1)의 상의 bmsAllL 2에서의 제j전개라 하자. 복사 횟수는 j+1이다.

    D(j) < C(j) < D(j+1)

child_val이 ytosk의 Val과의 일치를, child_between이 위 식 양쪽의 유한 번 도달을 증명한다. 따라서 기본열 항의 상으로 내려갈 수 있다(child_step). 또한 모든 전개 결과 D(j)에 대해 같은 j의 C(j)에서 D(j)로 내려갈 수 있다(child_cofinal). 이 공종성에서는 앞의 f의 정의역을 더 넓혔다.

### 만드는 법

[첫 전개](SuccContext.lean) D(0)은 T(b+1,n)의 상이다. D(j+1)의 맨 앞에서 D(j)의 길이보다 한 열 더 취한 것을 H(j)라 하자.

- b가 0 또는 후속 서수이면 C(j) = H(j)가 된다. [simple_hit](SuccTip.lean) 에 의해 접두사 탐색으로도 얻을 수 있다.
- b가 양의 극한 서수이면 H(j)의 값은 목표보다 엄밀히 작다. [tip_iff](SuccExact.lean) 가 한 열만 추가하는 방법의 성립 조건을 정확히 준다. C(j)는 H(j) 끝에 b의 마지막 표지를 한 번 더 붙인 것이 된다. [tagged_roots](SuccLimit.lean) 와 [tagged_standard](SuccReach.lean) 가 이 구성법과 표준성을 보장한다. 이 경우 접두사 탐색을 통한 C(j)의 재현은 아직 증명되지 않았다.

예를 들어 n = 0, j = 0이면 다음과 같다.

| b | D(0) | C(0) | D(1) |
|---|---|---|---|
| 0 | (000)(110) | (000)(110)(200) | (000)(110)(200)(310) |
| omega | (000)(111)(210)(320) | (000)(111)(210)(320)(410)(111) | (000)(111)(210)(320)(410)(520) |

[raw_between](SuccActual.lean) 는 행렬 값과 googology-lean의 기본열을 직접 비교한다. no_match에 의해 어떤 i와 j에서도 D(i)의 값은 제j기본열 항과 다르다. 모든 D(j)와 H(j)는 각각의 값을 입력하면 접두사 탐색으로 얻을 수 있다([copy_hit와 tip_hit](SuccInterval.lean)).

### 순위로의 귀착

[value_eq](SuccRank.lean) 가 다음을 증명한다.

    P(T(b+1,n+1)) = sup_j (value(D(j)) + 1)
    B(f(T(b+1,n+1))) = sup_j (B(D(j)) + 1)

여기서 value는 ytosk로 읽은 항을 서수로 해석한 것이다. rank_iff는 좌우의 순위 일치와 우변의 두 수열이 서로 공종인 것의 동치를 보인다. [rank_two](SuccInterval.lean) 에 의해 얼마든지 큰 n에 대해 얼마든지 큰 j에서 D(j)와 H(j) 중 하나의 순위와 값이 일치하면 원래 변환의 A(b+2)에서의 순위 보존이 따른다.

## 기본열을 한 단계 더 따라가기

[NextConvert.lean](NextConvert.lean) 의 `Ytosk.Inverse.Index.NextLayer.convert?` 를 g라 쓴다.
입력은 항 자체다. 어느 항의 기본열에 나타났는지, 몇 번째 항인지 지정할 필요는 없다.

- f에서 성공하는 입력에는 같은 행렬을 반환한다(extends_first).
- f의 정의역에 속하는 0 아닌 임의의 a에 대해 a의 제0항을 포함하여 모든 기본열 항을 변환할 수 있다(step).
- [Graph.val과 Graph.reach](NextGraph.lean)에 의해 g의 전역에서 ytosk의 Val이 입력과 일치하고 유한 번 전개에 의한 도달을 보존하고 반영한다. Graph.compare_rank에 의해 순위의 대소도 대응한다.
- f의 정의역의 모든 a에서 f(a)의 모든 전개 결과마다 거기로 내려갈 수 있는 g(b)가 있다. b는 a의 기본열 항으로 택할 수 있다(cofinal_at). 여기서 증인 b에 쓰는 정의역은 g의 것이다.

이하 a = T(b,n+1)이라 하고 a의 제i기본열 항을 c(i), f(a)의 bmsAllL 2에서의 제j전개를 D(j)라 쓴다. D(j)의 복사 횟수는 j+1이다.

| b | g에서의 변환 방법 |
|---|---|
| 0 | A(1) 미만의 모든 항을 기존에 증명된 구간에서 변환한다 |
| 후속 | [SuccDecode](SuccDecode.lean) 가 첨자, 탑 높이, 기본열 번호를 복원한다. 모든 i에서 D(i) < g(c(i)) < D(i+1) |
| 마지막 덧셈 단위가 omega^t이고 t가 양의 극한 | [BandStep](BandStep.lean) 와 [BandZero](BandZero.lean) 가 모든 i에서의 접두사 탐색 성공을 증명한다 |
| 마지막 덧셈 단위가 omega^(t+1) | [LinkSteps](LinkSteps.lean) 에 의해 g(c(j+1)) = D(j)이다. [LinkFirst](LinkFirst.lean) 가 제0항을 계산하고 f(T(b,n)) < g(c(0)) < D(0)을 증명한다 |

극한 첨자의 판정은 [BandCases](BandCases.lean) 에 의한다.
[NextDecode](NextDecode.lean) 의 number는 b의 마지막 지수를 따라 기본열 번호를 복원한다.
[NextConvert](NextConvert.lean) 의 convert_iff는 성공하는 입력과 출력을 [NextGraph](NextGraph.lean) 의 Graph로 특성화한다.
[both](NextCofinal.lean) 에 의해 양쪽 임의의 전개 결과 이상인 대응 쌍을 택할 수 있다.

### 마지막 지수가 후속일 경우의 제0항

b = a + omega^(t+1)이면 b의 제0기본열 항은 a가 된다.
[LinkFirst.matrixAt](LinkFirst.lean) 는 b의 행렬 뒤를 잇는 n+1개 열 중 마지막 열의 제2성분을 1 내린다.
a가 양수이면 a의 마지막 덧셈 단위 표지를 그 뒤에 다시 붙인다.
n = 0의 예를 보인다.

| b | g(c(0)) |
|---|---|
| omega | (000)(111)(200) |
| omega + omega | (000)(111)(210)(321)(410)(111) |

### g의 정의역에 한정한 공종성

[accepted_iff](NextDomain.lean) 에 의해 g의 정의역은 A(1) 미만의 모든 항과 원래의 A(b)에서 기본열을 0번, 1번, 2번 따라간 모든 항의 합집합이다.
[cofinal_iff와 step_closed_iff](NextBoundary.lean)는 g로 변환할 수 있는 x에 대해 다음 세 명제가 동치임을 보인다.

- x는 f의 정의역에 있거나 A(1) 미만이다.
- x의 모든 기본열 항을 g로 변환할 수 있다.
- g(x)의 모든 전개 결과마다 거기로 내려갈 수 있는 g(y)가 있다. y는 x의 기본열 항이다.

그 밖의 각 점 x에서는 [Point.prev](NextGap.lean) 가 g의 정의역 안에서 x 바로 앞의 항을 준다.
[Point.live](NextLive.lean) 에 의하면 g(x)의 마지막 열은 (000)이 아니므로 그 직전 항의 상을 엄밀히 초과하는 전개 결과를 택할 수 있다.
이 전개 결과는 g의 상에 들어가지 않는다. 이는 정의역을 g로 제한했을 때의 반례다.

### 전개 결과를 이용한 순위 계산

[IndexDescent](IndexDescent.lean) 는 f의 정의역 전체에서 복사 횟수 0을 포함한 모든 전개 값의 표준성, 부모로부터의 엄밀한 감소, 복사 횟수에 대한 넓은 의미의 단조성을 증명한다. 비어 있지 않은 출력에서는 행렬을 전개해서 읽은 값의 수열과 입력의 기본열이 서로 공종이다.

[IndexSup](IndexSup.lean) 는 위의 두 상한 식을 비어 있지 않은 모든 f(a)로 일반화했다.
[NextRank](NextRank.lean) 의 rank_of_children은 g로 변환할 수 있는 a의 기본열 항의 순위 보존에서 a의 순위 보존을 도출한다.
rank_of_points는 f의 정의역 너머 이번에 추가한 Point의 순위 보존을 가정한다. [NextChecked](NextChecked.lean) 의 rank_goal_iff에 의해 g 전역의 순위 보존은 [Fan 구간](Fan-ko.md)을 초과하는 Point에서의 순위 보존과 동치다. 이 부분이 아직 증명되지 않았다.
같은 파일의 checked는 googology-lean의 TransGoals 형식으로 단사성 증명과 한 단계 보존, 가환성, 전사성, 정의역 안의 모든 점에서의 공종성에 대한 반례를 정리한다.
