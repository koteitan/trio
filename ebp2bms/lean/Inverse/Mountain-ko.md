[← Back](../README.md) | [Chinese (Simplified)](Mountain-zh-Hans.md) | [Chinese (Traditional)](Mountain-zh-Hant.md) | [English](Mountain.md) | [Japanese](Mountain-ja.md) | [Korean](Mountain-ko.md)

# 제3성분이 1인 열이 이어지는 경우

[증명 방침](../../../rank.md) | [앞 구간](Normal-ko.md) | [계산 예시](ParadeExamples.lean)

w는 최소 무한 서수, W_a = psi_a(0)이라 하자. P는 (000)(111)을 나타낸다.
아래의 각 상단까지 0과 상단을 포함한 구간에서의 역함수, 순위 일치, 공종성, 탐색의 정확성을 Lean으로 증명했다.
전역에서의 감소성이나 공종성을 가정하지 않았다.

| 상단 | 행렬 | 역함수 |
|---|---|---|
| psi_0(W_w + W_2) | P (110)(221)(220) | [Badge.segment](BadgeCut.lean) |
| psi_0(W_w + W_w) | P (111) | [Mountain.segment](MountainCut.lean) |
| psi_0(psi_w(1)) | P (200) | [Parade.segment](ParadeCut.lean) |

[ParadeCut.lean](ParadeCut.lean) 의 run_iff는 계산 결과를 ytosk의 Val로 특성화한다.
rank_val은 googology-lean의 bmsAllL 2의 순위가 Term.val과 같음을 보인다.
search_iff는 SRO에서의 탐색에 충분한 횟수를 주면 같은 결과를 얻음을 보인다.

## 끝의 표지 전개하기

M(k)를 (000) 뒤에 (111)이 k개 이어지는 행렬이라 하자. P (200)의 제k전개가 M(k)다.
[Parade.run_line](ParadeCut.lean) 는 psi_0(W_w * k)의 원상이 M(k)임을 임의의 자연수 k에 대해 보인다.
k = 0에서는 (000)이 된다.

예를 들어 M(3)을 복사 횟수 3으로 전개하면 다음 행렬이 된다.

```text
(000)(111)(111) (110)(221)(221) (220)(331)(331)
```

[Tags.lean](Tags.lean) 에서는 유한 첨자의 부모 바로 아래에 있는 (221)이나 (331) 같은 표지를 다룬다.
같은 깊이에 놓인 표지 k개의 기여는 W_w * k다.
[Flights.lean](Flights.lean) 의 expand_band는 부모와 표지의 복제를 계산하고 trail_run은 그 정규화를 추적한다.
위 예의 값은 psi_0(W_w * 2 + psi_2(W_w * 2))다.

## 기본열과의 비교

마지막 표지를 전개해도 대응하는 항의 기본열 자체가 얻어진다고는 할 수 없다.
위 예에서 마지막 (331)을 둘 다 제거한 다음 행렬을 생각하자.

```text
(000)(111)(111) (110)(221)(221) (220)
```

이 행렬의 값은 psi_0(W_w * 2 + W_2)이며 M(3)에 대응하는 항의 기본열 제2항과 일치한다.
행렬 쪽에서는 복사 횟수 2인 전개를 접두사로 갖고 복사 횟수 3인 전개의 접두사가 된다.

[MountainWall.lean](MountainWall.lean) 의 between_trail과 trail_piece는 일반적인 깊이와 복사 횟수에서 이 중간 행렬을 만든다.
Wall.up은 부모에서의 정규화를 거쳐도 기본열과의 대응이 보존됨을 보인다.
[MountainRoot.lean](MountainRoot.lean) 의 Wall.solve는 중간 행렬을 써서 행렬 쪽과 항 쪽 모두에서 공종성을 보인다.
그 결과 도중의 모든 표준 행렬도 귀납법으로 다룰 수 있다.

전역 증명에 남은 경우는 [Gaps.complete_above_parade](ParadeGaps.lean) 에 정리했다.
