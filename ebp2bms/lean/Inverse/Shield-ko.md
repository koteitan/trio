[← Back](../README.md) | [Chinese (Simplified)](Shield-zh-Hans.md) | [Chinese (Traditional)](Shield-zh-Hant.md) | [English](Shield.md) | [Japanese](Shield-ja.md) | [Korean](Shield-ko.md)

# 원래 exbToTrio를 포함하는 구간에서의 상계

[첨자 omega+1의 구간 분할](OmegaPartition-ko.md) | [첨자별 변환](Index-ko.md) | [전역 증명과의 관계](Width-ko.md) | [구간 정리](IndexLocalize.lean)

w는 omega, W_x = psi_x(0), A(x) = psi_0(W_x)라 하자. googology-lean의 원래 변환은 0 < x < epsilon_0에서 A(x)를 표준 행렬로 변환한다. 여기서는 그 출력과 출력에서 임의 횟수만큼 전개하여 얻는 **모든 행렬**을 조사한다.

## 행렬로 구간 판정하기

행렬의 제1성분이 정하는 부모와 자식 관계를 쓴다. 부모와 자식의 제3성분이 모두 1이면 그 자식에 표지를 붙인다. 표지가 붙은 열의 모든 자손에도 표지를 붙인다.

- 표지가 붙은 열의 자식은 반드시 제2성분이 0이다. 이 조건을 Pure라 한다.
- 또한 표지가 붙은 열에서 아래로 부모와 자식 사이의 변을 따라갈 수 있는 횟수는 최대 n번이다. 이 조건을 Layer n이라 한다.

표준 행렬에 대해 다음 표의 각 행에서 세 조건은 서로 동치다. 행렬의 대소는 사전식 순서로 비교한다. M 자체도 0번 전개한 결과로 센다.

| 행렬의 조건 | M의 범위 | M에서 임의 횟수만큼 전개한 행렬의 ytosk 값 |
|---|---|---|
| Pure | M < 000 111 211 300 410 | 모두 A(epsilon_0) 미만 |
| Layer n | M < 000 111 211 300 400 ... (3+n,0,0) | 모두 A(u(n+3)) 미만 |

u(0) = 0, u(k+1) = w^u(k)이다. n = 0일 때 행렬 쪽 상단은 000 111 211 300이다. 상단 자체의 값은 오른쪽 칸의 상단과 같다.

- [pure_iff와 all_original](IndexShield.lean)은 Pure를 특성화하고 원래 사상의 모든 출력에서 전개해도 Pure가 보존됨을 보인다.
- [subscript와 interval_iff](IndexSubscripts.lean)는 각 열의 첨자 v가 표준항이고 epsilon_0 미만임을 보이고 평가값의 상계도 준다. 표지가 붙은 열의 자식부터 그 아래는 제2성분이 모두 0이므로 연결부를 통해 v에 들어오는 항은 0, 합, w의 거듭제곱만으로 이루어진다.
- [layer_iff와 original_line](IndexLevels.lean)은 Layer n을 특성화한다. 그 상단은 원래 exbToTrio가 A(u(n+3))에 대해 반환하는 행렬과 같다.
- [below_index와 separates](IndexLevelsRank.lean)는 Layer n이면 각 열의 v가 u(n+3) 미만이며 평가값이 표의 범위에 들어감도 보인다.

이는 무조건적인 상계다. 값이 오른쪽 칸의 모든 표준항을 정확히 한 번씩 취함은 아직 증명하지 못했다.

## 순위 보존에 사용하는 방법

[Width의 남은 명제](Width-ko.md)에서 입력 항 a를 A(epsilon_0) 미만으로, 행렬 M을 Pure로 제한한다. 이 범위에서만 명제를 증명해도 [ranks](IndexLocalize.lean) 에 의해 원래의 모든 양의 첨자에서 TrioRankAt이 따른다.

이 제한을 가능하게 하는 것은 [candidate_iff](IndexInitial.lean) 이다. M 미만인 행렬에서 증명이 끝났을 때 M과 같은 순위의 항 a가 A(epsilon_0) 미만인 것과 M이 Pure인 것은 동치다. 특히 M이 Pure이면 위 표의 둘째 행에서 M을 포함하는 유한한 n을 택할 수 있다. M의 모든 전개 결과에서 순위를 평가값으로 대체하여 M의 순위가 A(u(n+3)) 이하임을 알 수 있다.

[closure](IndexLocalize.lean) 가 동치를 보이는 대상은 이 구간 전체에서의 평가, 감소성, 공종성을 모은 Earlier top이다. 원래 사상의 출력점에서만의 순위 보존에는 충분조건을 준다. x = 0의 원래 출력은 빈 행렬이므로 종전처럼 [확장 사상](Index-ko.md)에서 보정한다.
