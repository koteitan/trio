[← Back](../README.md) | [Chinese (Simplified)](Lift-zh-Hans.md) | [Chinese (Traditional)](Lift-zh-Hant.md) | [English](Lift.md) | [Japanese](Lift-ja.md) | [Korean](Lift-ko.md)

# psi_0(W_w + psi_0(W_w)) 이하의 역함수

[변환과 증명](Lift.lean) | [구간의 공통 성질](Interface.lean) | [앞 구간](Stack-ko.md)

`H = psi_0(W_w)` 라 하자. `Ytosk.Inverse.Lift.segment.convert` 는
`psi_0(W_w + H)` 이하의 가산 표준항과 사전식 순서로 `(000)(111)(100)(211)` 이하인 표준 행렬 사이의 전단사다.
상단과 빈 행렬을 포함한다. [Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean) 를 그대로 사용한다.

## 변환 규칙

`x <= H` 에서 항 x에 대응하는 행렬을 M이라 하자.
`psi_0(W_w + x)` 에 대응하는 행렬은 M의 첫째 행 각 성분에 1을 더하고 맨 앞에 두 열 `(000)(111)` 를 붙인 것이다(`run_wrap`).

| x | M | psi_0(W_w + x)에 대응하는 행렬 |
|---|---|---|
| 0 | 빈 행렬 | (000)(111) |
| w | (000)(100) | (000)(111)(100)(200) |
| psi_0(W_1) | (000)(110) | (000)(111)(100)(210) |
| H | (000)(111) | (000)(111)(100)(211) |

```lean
import Inverse.Lift
open Ytosk.Inverse.Lift Googology.Notation.ExBuchholz

#eval segment.run? (.psi .nil (.cons Term.tw .nil (.psi .nil Term.tW)))
-- some [(0, 0, 0), (1, 1, 1), (1, 0, 0), (2, 1, 0)]
```

`run?` 는 합을 포함한 구간 내 모든 표준항을 다룬다. 구간 밖이거나 비표준이면 `none` 을 반환한다.
앞 구간의 변환 결과와 일치함은 `extends_stack` 에서 증명했다.

## BMS의 순위

[googology-lean의 순위](https://github.com/koteitan/googology-lean/blob/main/Googology/Rank.lean)는 한 번의 전개로 갈 수 있는 곳들의 순위로 정해지는 서수다.
[3행 BMS](https://github.com/koteitan/googology-lean/blob/main/Googology/Trans/BMS/common/AllL.lean)에서는 빈 행렬이 정지 상태다.

```text
rank([]) = 0
rank(M)  = sup { rank(M[n]) + 1 | n = 0, 1, 2, ... }   (M이 비어 있지 않을 때)
```

여기서 `M[n]` 은 `bmsAllL 2` 의 첨자 n에 의한 전개다. ytosk의 BM4에서 복사 횟수는 n+1이다.
BM4는 복사 횟수 0도 허용한다. 양쪽의 순위 일치는 [bm4_rank](../Inverse.lean) 에서 증명했다.

- `Cut.rank_injective` 는 SRO 미만의 모든 표준 행렬에 대해 순위가 같으면 행렬도 같다는 것을 보인다.
- `Lift.run_iff_rank` 는 가산 표준항 a와 SRO 미만의 표준 행렬 M 중 적어도 하나가 이번 구간에 들어갈 때 다음 동치를 보인다.

```text
segment.run? a = some M  <=>  rank(M) = Term.val(a)
```

둘 다 구간 밖일 때는 좌변이 항상 거짓이므로 이 동치를 주장하지 않는다.

## 공종성과 남은 문제

`goals` 에서는 단사성·전사성·공종성·순위 보존을 추가 가정 없이 증명했다.
한 번의 전개 보존과 전개와의 가환성에는 [이전과 같은 반례](../README-ko.md)가 있다.
모든 3행 행렬을 공역으로 삼는 `goalsAll` 에는 전사성에도 반례가 있다.

`rank_inverse_iff_above` 는 SRO 미만 전체에서 순위를 보존하는 역함수가 전단사가 될 필요충분조건을 보인다.
대상은 이번 상단보다 사전식으로 크고 마지막이 영열이 아닌 SRO 미만의 표준 행렬 M이다.
그 평가값 v(M)이 표준항이고 임의의 자연수 k에 대해 다음을 만족하는 복사 횟수 n이 존재함은 아직 증명되지 않았다.

```text
n >= k + 2
v(M)[k] <= v(expand M n) < v(M)
```
