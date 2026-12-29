[← Back](../README.md) | [Chinese (Simplified)](Locate-zh-Hans.md) | [Chinese (Traditional)](Locate-zh-Hant.md) | [English](Locate.md) | [Japanese](Locate-ja.md) | [Korean](Locate-ko.md)

# 역변환을 어디까지 보장할 수 있는가

[순위의 증명](../../../rank.md) | [순위가 일치하는 구간](Fan-ko.md) | [탐색 예시](LocateExamples.lean)

`Locate.run a fuel` 는 SRO에서 전개하며 앞에서부터 열을 하나씩 읽고 ytosk의 값과 입력 항을 비교한다. 너무 크면 그 접두사를 전개하고 너무 작으면 다음 열을 읽는다. 열이 부족해지면 복사 횟수를 두 배로 늘린다. 탐색 중단은 원상이 없음을 뜻하지 않는다.

[LocateTerm.lean](LocateTerm.lean) 의 `Hit a D` 는 이 탐색이 D를 반환한다는 명제다. 후보 D가 주어지면 [LocateBound.lean](LocateBound.lean) 에 의해 열 개수 n에 대해 2n(n+1)^2번으로 판정할 수 있다. n은 출력 길이다.

| 가정 | 증명한 내용 |
|---|---|
| 입력이 표준항이고 탐색 성공 | 출력은 표준 행렬이며 ytosk의 Val은 입력 항과 같다. Hit.sound |
| 두 탐색 모두 성공 | 도달 관계를 보존하고 반영한다. Hit.reach. 순위의 대소도 일치한다. Hit.compare_rank |
| 더 작은 모든 항에서 탐색 성공 | 항의 순위 <= 출력의 순위. [Hit.lower](LocateCover.lean) |
| 더 작은 모든 행렬이 탐색의 상에 속함 | 출력의 순위 <= 항의 순위. [Hit.upper](LocateCover.lean) |

[accepts](LocateMatrix.lean) 는 정확히 SRO를 제외한 표준 행렬을 판정한다.
[descent_iff](LocateCut.lean) 에 의해 모든 표준 행렬에서 값으로부터의 왕복이 성공하는 것과 ytosk 값의 감소성 Desc3는 동치다.
[total_of_cof](LocateCover.lean) 에 의해 EvalCof만으로 모든 표준항의 탐색 성공을 도출할 수 있다.

## 전역에서 남은 문제

[closed_iff](LocateClosed.lean) 는 전역 목표와 다음 명제가 동치임을 보인다. 모든 Hit a D에 대해

1. a의 기본열의 각 항 b에 대해 Hit b E인 E가 있다.
2. D의 각 전개 결과 E에 대해 Hit b E인 b가 있다.

이 두 조건을 합쳐 Closed a D라 부른다. 둘 다 성립하면 googology-lean의 실제 전개에 대해서도 여러 단계의 도달과 공종성이 따른다. 전역의 Closed는 아직 증명되지 않았다.

## SRO의 전개 결과에서의 증명

W_x = psi_x(0)이라 하고 F(k,x)는 x에 W를 k+1번 적용한 뒤 psi_0로 감싼 항이라 하자.
A(k) = SRO[k+1], B(k,n) = A(k)[n]이라 하자. 대괄호는 복사 횟수 0을 포함한 ytosk 전개를 나타낸다.
[marker](LocateMarkers.lean) 는 A(k)의 값 F(k,W_1)에서 시작하는 탐색의 성공을 보인다.

[LocateMarkerSteps.lean](LocateMarkerSteps.lean) 에서는 F(k,W_1)의 googology-lean 제n기본열 항을 1에 F(k,.)을 n+1번 적용한 항으로 계산했다. 그 원상 I(k,n)은 다음을 만족한다.

    B(k,n) < I(k,n) < B(k,n+1)

여기서 < 는 행렬 순위의 대소를 나타낸다. 따라서 기본열의 한 단계와 행렬의 한 단계는 어떤 번호를 골라도 일치하지 않는다. googology-lean의 행렬 쪽 제n전개는 B(k,n+1)이므로 I(k,n)과 I(k,n+1) 사이에 있다. Marker.raw_between이 양쪽의 도달을, Marker.closed가 위 두 조건을 보인다.
