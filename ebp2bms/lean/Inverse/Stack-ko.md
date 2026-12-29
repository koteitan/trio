[← Back](../README.md) | [Chinese (Simplified)](Stack-zh-Hans.md) | [Chinese (Traditional)](Stack-zh-Hant.md) | [English](Stack.md) | [Japanese](Stack-ja.md) | [Korean](Stack-ko.md)

# psi_0(W_w + w) 이하의 역함수

[증명과 실행 예시](Stack.lean) | [구간의 역함수](Cut.lean) | [행렬의 연결](Blocks.lean) | [이전 구간](README-ko.md)

`Ytosk.Inverse.Stack.segment.convert` 는 `psi_0(W_w + w)` 이하의 가산 표준항을
사전식으로 `(000)(111)(100)(200)` 이하인 표준 행렬로 변환한다. 양 끝을 포함한다.
`(100)` 은 한 열 `(1,0,0)` 의 약기다. 평가에는 [Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean) 를 쓴다.
이 구간에서는 `Desc3` 도 `EvalCof` 도 가정하지 않는다.

## 사용법

```lean
import Inverse.Stack
open Ytosk.Inverse.Stack Googology.Notation.ExBuchholz

#eval segment.run? (.psi .nil (.cons Term.tw .nil Term.tw))
-- some [(0, 0, 0), (1, 1, 1), (1, 0, 0), (2, 0, 0)]
```

`run_iff` 는 출력이 `some M` 이 되는 필요충분조건을 준다.
행렬이 SRO 미만의 표준 행렬이고 상단 이하이며 입력 항이 그 행렬의 값이라는 것이다.
구간 밖이거나 비표준인 항에는 `none` 을 반환한다. 탐색 한도는 필요 없다.
`extends_interval` 와 `extends_blocks` 에 의해 이전 구간에서 얻은 결과는 변하지 않는다.

## googology-lean의 변환 사상의 성질

| 성질 | 대응하는 표준 행렬의 구간으로 (`goals`) | 모든 3행 행렬로 (`goalsAll`) |
|---|---|---|
| 한 번의 전개 보존 | 반례 있음 | 반례 있음 |
| 전개와의 가환성 | 반례 있음 | 반례 있음 |
| 단사성 | 증명 완료 | 증명 완료 |
| 전사성 | 증명 완료 | 반례 있음. SRO의 원상이 없음 |
| 공종성 | 증명 완료 | 증명 완료 |
| 순위 보존 | 증명 완료 | 증명 완료 |

공종성이란 변환 후 행렬을 한 번 전개한 결과에 원래 항을 한 번 전개하여 변환한 뒤
거기서 행렬을 유한 번 전개하면 도달할 수 있다는 뜻이다. 0번도 허용한다.
한 번의 전개 보존에는 `psi_0(W_w)[0] = w` 가 반례다. 대응하는 행렬 사이에는 최소 두 단계가 필요하다.

## 상단까지의 증명

`L(k)` 를 `(000)(111)` 뒤에 `(100)` 를 k열 나열한 행렬이라 하자.
`v` 는 Ytosk의 평가, `M[n]` 는 복사 횟수 n으로 전개함을 나타낸다.

```text
S = (000)(111)(100)(200)
v(S) = psi_0(W_w + w)
S[n] = L(n)
v(L(k)) = psi_0(W_w + k)
v(L(k+1)[n]) = v(L(k)) * n
```

마지막 식에서는 전개하면 `L(k)` 가 n개 놓인다. n이 0이면 빈 행렬이 된다.
`Tree.join` 는 영열을 경계로 행렬을 연결하고 그 후의 전개에서도 값의 감소와 공종성을 보인다.
이를 k에 대한 귀납법에 쓴 것이 `line_tree` 이다.
`Cut.convert` 는 목표값 이상이 되는 최초의 전개를 선택하며 진행한다. 값이 엄밀히 감소하므로 멈춘다.

## SRO 미만 전체에서 남은 조건

`rank_inverse_iff_above` 에 의해 전역에서 순위를 보존하는 역함수가 전단사가 될 필요충분조건은
`Above` 이다. 대상은 SRO 미만의 표준 행렬 중 사전식으로 S보다 크고 끝이 영열이 아닌 행렬 M이다.
그 값이 표준항이고 임의의 자연수 k에 대해 다음을 만족하는 n이 존재함은 아직 증명되지 않았다.

```text
n >= k + 2
v(M)[k] <= v(M[n]) < v(M)
```

여기서 `v(M)[k]` 는 항의 기본열 제k항이다.
