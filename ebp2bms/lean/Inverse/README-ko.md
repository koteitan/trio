[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# Ytosk의 역함수에서 공종성을 증명한 범위

[전역에서의 문제](../README-ko.md) | [구간 증명](Cofinal.lean) | [실행 예시](Examples.lean) | [상단의 배수](Multiples.lean) | [남은 조건](Remaining.lean)

`H = psi_0(W_w)` 로 쓴다. `W_w` 는 첨자가 `w` 인 대문자 오메가다.
`0 <= a <= H` 의 모든 가산 표준항에 대해 `Interval.convert` 는 탐색 한도 지정 없이 계산할 수 있다.
`Desc3` 와 `EvalCof` 를 가정하지 않는다. 평가 관계는 [Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean) 를 그대로 쓴다.

`Interval.image` 에 의한 상은 셋째 행이 모두 0인 표준 행렬에 상단 `(0,0,0)(1,1,1)` 을 더한 집합이다.
빈 행렬도 포함한다. 표준 행렬이라면 두 번째 열의 제3성분이 0인지 여부만으로 두 행 범위를 판정할 수 있다.
열이 부족하면 0으로 읽는다(`std2_test`).

| 성질 | 이 구간에서 위의 상으로 가는 사상 |
|---|---|
| 정의 | 계산 가능. 평가 관계와의 동치는 `spec` |
| 한 번의 전개 보존 | 반례 있음 |
| 전개와의 가환성 | 반례 있음 |
| 단사성 | `injective` |
| 전사성 | `onto` |
| 공종성 | `cofinal`, `full_cofinal` |
| 순위 보존 | `rank`, `full_rank`, `rank_val` |

`Interval.goals` 와 `Interval.goalsAll` 는 googology-lean의 `TransGoals` 이다.
후자의 공역은 `bmsAllL 2` 의 모든 행렬이므로 전사성에 반례가 있다.

## 계산

```lean
import Inverse.Cofinal
open Ytosk.Inverse.Interval Googology.Notation.ExBuchholz

#eval run? Term.tw
-- some [(0, 0, 0), (1, 0, 0)]
#eval run? (.cons .nil Term.tW Term.tw)
-- some [(0, 0, 0), (1, 1, 0), (0, 0, 0), (1, 0, 0)]
```

`run?` 는 항의 표준성과 범위를 판정하고 범위 밖이거나 비표준이면 `none` 을 반환한다.
`run_iff` 가 출력의 필요충분조건을 준다.
기존 Lean 구현 `search` 도 이 구간에서는 충분히 큰 유한 한도에서 같은 답을 반환한다(`search_iff`).
Python 구현의 접두사를 사용한 탐색의 종료성은 별개 문제로 남는다.

## 공종성의 두 방향

- `eval_cof` 는 행렬 값보다 작은 임의의 표준항 `t` 에 대해 값이 `t` 이상이 되는 전개가 있음을 보인다. 이로써 역함수의 각 단계에서 복사 횟수를 선택할 수 있다.
- `cofinal` 는 변환된 행렬을 한 번 전개한 결과에 원래 항을 한 번 전개하여 변환한 뒤 행렬을 유한 번 전개하여 도달할 수 있음을 보인다. 0번도 허용한다.

증명에서는 서로 다른 복사 횟수에서 길이가 다르면 전개 값도 다르다는 사실을 사용한다.
그러므로 그 값들에 자연수로 첨자를 붙이면 첨자는 위로 유계가 아니다(`large_index`).
한편 `H[0] = w` 에는 행렬 쪽에서 최소 두 단계가 필요하다.
`k >= 1` 이면 `H[k]` 은 상단을 복사 횟수 `k+1` 로 전개한 행렬에 대응한다(`high_match`).

## 3행 전체에서 남은 부분

`P = (0,0,0)(1,1,1)(1,0,0)` 의 값은 `psi_0(W_w + 1)` 이다.
복사 횟수 `n` 에서의 전개 값은 `H * n` 이며 Ytosk의 기본열 제 `n` 항과 일치한다(`Multiples.exact_fs`).

`Remaining.full_inverse_iff` 에 의해 SRO 미만 전체에서 순위를 보존하는 역함수의 전단사성까지 보이려면
다음 조건 `Bounds` 가 필요충분하다. **이 조건의 일반 증명은 미완성이다**.

대상은 SRO 미만이고 길이 3 이상이며 두 번째 열이 `(1,1,1)` 이고 끝이 영열이 아닌 표준 행렬 중 `P` 을 제외한 것이다.
각 행렬 `M` 의 값 `v(M)` 가 표준항이고 모든 자연수 `k` 에 대해 다음을 만족하는 복사 횟수 `n` 이 있으면 된다.
여기서 `v(M)[k]` 는 Ytosk의 기본열을 나타낸다.

```text
n >= k + 2
v(M)[k] <= v(expand M n) < v(M)
```

복사 횟수를 늘리면 이전 전개는 새 전개의 접두사가 된다.
이 관계와 BM4의 정초 귀납법으로부터 모든 복사 횟수에서의 감소성이 따른다.
