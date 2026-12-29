[← Back](../README.md) | [Chinese (Simplified)](Normal-zh-Hans.md) | [Chinese (Traditional)](Normal-zh-Hant.md) | [English](Normal.md) | [Japanese](Normal-ja.md) | [Korean](Normal-ko.md)

# 정규화를 포함하는 유한 첨자의 가지와 순위 보존

[순위 증명 방침](../../../rank.md) | [앞 구간](Levels-ko.md) | [실행 예시](NormalExamples.lean)

여기서는 w를 최소 무한 서수로, W_a를 psi_a(0)으로 쓴다.
P = (000)(111)이라 하고 V(x) = psi_0(W_w + psi_1(x))라 놓는다.

## 역함수를 사용할 수 있는 구간

| 상단 | 대응하는 행렬 | 역함수 |
|---|---|---|
| V(W_3 + W_1) | P (110)(220)(330)(210) | [After.segment](AfterCut.lean) |
| V(W_w) | P (110)(221) | [Ridge.segment](RidgeCut.lean) |

양 끝을 포함하여 0에서 시작하는 구간에 대해 표준 행렬로의 전단사, 순위 보존, 공종성 및 SRO에서의 탐색의 정확성을 Lean으로 증명했다.
ytosk의 Val과 googology-lean의 bmsAllL 2를 사용한다.
전역의 감소성이나 공종성은 가정하지 않았다. 한 번의 전개 보존과 가환성에는 [반례](../README-ko.md)가 있다.

[RidgeCut.lean](RidgeCut.lean) 에서 쓸 수 있는 주요 정리를 정리한다.

| 정리 | 내용 |
|---|---|
| Ridge.run_iff | 역함수가 행렬을 반환하는 조건을 표준성, 상단과의 사전식 비교, Val로 특성화한다 |
| Ridge.rank_val | 변환 결과의 bmsAllL 2 순위는 변환 전의 Term.val과 같다 |
| Ridge.run_iff_rank | 항이나 행렬 중 적어도 하나가 구간 안에 있으면 순위 일치로 판정할 수 있다 |
| Ridge.search_iff | 구간 내 항에 대한 횟수 제한 탐색의 성공과 구간 역함수의 결과가 동치다 |
| Ridge.run_stairs | V(W_(n+2))는 P 뒤에 (110)부터 길이 n+2의 계단을 붙인 행렬로 돌아간다 |
| Ridge.run_child | V(psi_(k+2)를 0에 n+1번 적용한 항)는 길이 k+3인 계단의 제n+1전개로 돌아간다 |

## 정규화를 추적하는 이유

예를 들어 P (110)(220)(330) 내부에서는 psi_1(psi_2(W_3))을 그대로 쓸 수 없다.
ytosk의 sf에 의해 psi_1(W_3)으로 바뀐다. 계단 길이만 매개변수로 삼아 값을 계산해도
그 아래 임의의 가지에서 이 처리가 올바른지는 아직 알 수 없다.

[NormalFrame.lean](NormalFrame.lean) 의 Run은 각 노드마다 두 값을 갖는다.
x는 정규화한 자식의 기여를 나열한 합이며 b는 부모 첨자 a를 사용해 spArg a 0 x를 계산한 결과다.
Run.read와 [RecordSum.lean](RecordSum.lean) 에 의해 같은 부분 트리를 큰 행렬 안에서
읽을 때도 자식의 기여가 x의 각 항과 일치한다. Frame은 맨 오른쪽 자식을 붙이기 전후의 순서와 정규형 조건을 갖는다.
[NormalFocus.lean](NormalFocus.lean) 에서는 표준 행렬의 부모 조건을 써서 맨 오른쪽 노드에서 어떤 전개가 일어나는지 분류했다.

## 증명의 흐름

1. 마지막 열이 양의 유한 첨자를 가질 때는 행 1의 부모까지 거슬러 올라간다.
   [NormalBranch.lean](NormalBranch.lean) 의 Branch.drop으로 마지막 열을 제거하여 얻은 값을 기본열 첫 항과 비교한다.
   [NormalCopies.lean](NormalCopies.lean) 에서는 이를 출발점으로 삼아 같은 가지를 옮기면서 복제한다.
   [NormalSpan.lean](NormalSpan.lean) 는 복제의 시작점이 BM4의 부모와 일치함을 보인다.
2. 정규화에서 중간 노드가 사라지는 경우 기본열의 첨자가 하나 어긋날 수 있다.
   [NormalDiagonal.lean](NormalDiagonal.lean) 와 [NormalActive.lean](NormalActive.lean) 로 그 어긋남을 추적하고
   [NormalRoot.lean](NormalRoot.lean) 에서 n+2개 복사본의 평가값이 원래 값보다 작고 기본열 제n항 이상임을 보였다.
3. 행렬 맨 앞에서부터 복제할 때는 바로 전 전개에서 얻은 가산 행렬을 다음 복사본에 쓴다.
   [NormalZero.lean](NormalZero.lean) 와 [NormalCap.lean](NormalCap.lean) 가 이 경우를 다룬다.
4. 끝이 가산 부분 트리일 때 극한이면 [NormalLimit.lean](NormalLimit.lean) 에서 부분 트리의 기본열로 근사한다.
   후속이면 [NormalRepeat.lean](NormalRepeat.lean) 에서 부모까지 함께 복제한다.
   [NormalSequence.lean](NormalSequence.lean) 는 이 공종 수열들에서 전개 결과 전체에 대한 결론을 얻는다.
5. [NormalResolve.lean](NormalResolve.lean) 의 resolve는 BM4 전개 관계에 대해 정초 귀납법을 적용한다.
   exhaust는 원자적 행렬에 대해 더 작은 표준 행렬이 이 표현으로 모두 나타남을 보인다.
   [NormalRidge.lean](NormalRidge.lean) 의 Ridge.tree와 Ridge.range는 임의 길이의 계단으로 상단과 그 아래 구간을 처리한다.

## 전역과의 차이

[RidgeGaps.lean](RidgeGaps.lean) 의 complete_above_ridge는 전역 명제를 다음 두 증명으로 귀착한다.
여기서 P는 Gaps.High를 만족하는 일반적인 접두사다.

- P (110)(221) 뒤에 열이 더 이어지는 경우.
- [pack](Branches-ko.md) 바로 뒤가 (111), (200), (210) 중 하나인 경우.

이 가지들에서도 모든 표준 행렬의 순위 보존을 증명했다는 뜻은 아니다.
