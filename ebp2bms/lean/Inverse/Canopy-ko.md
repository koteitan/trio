[← Back](../README.md) | [Chinese (Simplified)](Canopy-zh-Hans.md) | [Chinese (Traditional)](Canopy-zh-Hant.md) | [English](Canopy.md) | [Japanese](Canopy-ja.md) | [Korean](Canopy-ko.md)

# ytosk의 역함수를 합으로 확장하기

[앞 구간](Arch-ko.md) | [역함수](CanopyOrder.lean) | [정의역과 예시](CanopyChecked.lean) | [순위 보존에 남은 조건](CanopyReduction.lean)

w는 omega, W_i = psi_i(0), U(x) = psi_w(x)라 쓴다.
Lean의 진입점은 `Ytosk.Inverse.Canopy.run?` 이다. 입력은 googology-lean의 `Term` 이고 출력은 `Option Mat` 이다.

## 입력과 출력

[domain](CanopyChecked.lean) 에 의해 가산 표준항의 변환은 다음 중 하나를 만족할 때만 성공한다.

- [Arch](ArchCut.lean) 에서 증명한 C = psi_0(U(W_w + 2)) 이하의 항.
- 다음 모양의 항. 각 x_i는 표준항이라 한다.

      psi_0(U(W_w + x_1) + ... + U(W_w + x_k))
      k >= 1,  C >= x_1 >= ... >= x_k > 0

둘째 모양에서는 맨 앞에 000을 둔다. 각 x_i를 Arch로 변환하고 모든 열의 제1성분에 2를 더해 111 210 뒤에 붙인다.
두 방법을 다 쓸 수 있을 때의 답은 일치한다([extends_old, extends_new](CanopyOrder.lean)).

| x의 리스트 | 출력 |
|---|---|
| 2 | 000 111 210 200 200 |
| 3 | 000 111 210 200 200 200 |
| 2, 1 | 000 111 210 200 200 111 210 200 |
| w | 000 111 210 200 300 |

[run_sound](CanopyOrder.lean) 는 출력이 표준 행렬이며 ytosk의 Val로 원래 항으로 돌아감을 보인다.
변환할 수 있는 임의의 두 항 사이에서 양의 유한 번 전개로 도달할 수 있다는 조건은 변환 전후에 동치다.
[reach](CanopyOrder.lean) 는 trio, [bms_reach](CanopyChecked.lean) 는 googology-lean의 bmsAllL 2에 대한 정리다.

## 같은 번호의 기본열 항과 어긋나는 예

    P = 000 111 210 200 200
    A = P 111 210 200
    t = U(W_w + 2)
    R = U(W_w)
    a = psi_0(t + U(W_w + 1))

여기서 n은 행렬의 복사 횟수이며 ψ의 기본열도 0부터 센다.
마지막 200이 사라지면 끝에 남은 111 210은 내부의 111 210과 다른 값을 갖는다.

| n | expand A n | ytosk의 평가값 | a[n] |
|---|---|---|---|
| 0 | P | psi_0(t) | psi_0(t) |
| 1 | P 111 210 | psi_0(t + U(W_1)) | psi_0(t + R) |
| 2 | P 111 210 111 210 | psi_0(t + R + U(W_1)) | psi_0(t + R + R) |

[branch_between](CanopyStep.lean) 에 의해 이 예에서는 모든 n >= 1에 대해 다음이 성립한다.

    a[n-1] < evaluate (expand A n) < a[n]

[interleave](CanopySup.lean) 는 변환에 성공한 모든 비어 있지 않은 행렬에 대해 양쪽 전개 결과의 값이 서로 공종임을 보인다.
여기서 bmsAllL 2의 제i항은 복사 횟수 i+1에 해당한다.
[value_sup](CanopySup.lean) 에 의해 입력 항의 서수는 이 행렬들을 평가하여 얻은 각 서수에 1을 더한 것들의 상한과 같다.

## 기본열의 항 자체를 변환하면 어떻게 되는가

위 예에서 끝의 1을 바꾼 경우에도 앞부분의 길이와 무관하게 다음이 성립한다.

- 끝이 1이면 복사 횟수 n >= 1에서 위의 엄격한 부등식이 성립한다([last_one](CanopyExact.lean)).
- 끝이 y+1이고 y > 0이면 모든 n >= 0에서 a[n]을 변환한 행렬과 expand A n이 일치한다([successor_commutes](CanopyExact.lean)).
- 끝이 1보다 크면 극한수인 경우까지 포함하여 양의 번호를 갖는 모든 기본열 항과 행렬의 전개 결과가 변환으로 대응한다([images](CanopyBridge.lean)).

마지막 경우에 기본열 항 a[n]의 변환 결과를 B(n)이라 쓰자.
[sandwich](CanopyBridge.lean) 에 의하면 임의의 k >= 0에 대해 k < i < j가 존재하며 다음과 같이 도달할 수 있다. 각 화살표는 trio에서 양의 유한 번 전개를 나타낸다.

    B(j+1)  -->  expand A i  -->  B(k+1)

여기서는 행렬 자체의 도달 관계를 비교하며 순위 보존 가정은 쓰지 않는다.

## 순위 보존에 남은 문제

위의 상한에 쓴 것은 전개 결과 행렬을 ytosk로 읽은 값이다.
행렬 자체의 순위와의 일치는 C까지의 전체 구간에서 증명했지만 C보다 위에서는 아직 일반적으로 보이지 못했다.

[rank_iff](CanopyReduction.lean) 는 000 111 210 210 이하의 모든 표준 행렬에서의 순위 보존이 다음 조건 Tails와 동치임을 보인다.

- 000 111 210 200 200보다 크고 000 111 210 210보다 작은 표준 행렬 중 `trunk S` 에 111 210을 한 번 이상 연결한 것을 생각하자.
- S는 `Good S` 를 만족한다. 즉 각 블록의 내부는 비어 있지 않고 전개 트리의 증명이 있으며 전체에 대응하는 항도 표준항이다.
- 이 모양의 각 행렬에 대해 거기서 출발하는 전개 트리 전체가 `Certified` 임을 보이는 일이 남는다. 끝의 111 210에 대한 평가만으로는 충분하지 않다.

이 상단까지의 전체 구간과 이번에 `run?` 가 처리할 수 있는 입력의 집합은 다르다.
