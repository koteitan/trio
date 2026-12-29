[← Back](../README.md) | [Chinese (Simplified)](Correspondence-zh-Hans.md) | [Chinese (Traditional)](Correspondence-zh-Hant.md) | [English](Correspondence.md) | [Japanese](Correspondence-ja.md) | [Korean](Correspondence-ko.md)

# ytosk 평가와 표준 트리오 수열 전역에서의 대응

[Correspondence.lean](Inverse/Correspondence.lean) 에 양방향 변환과 그 증명을 정리했다.
[이전 설명](README-ko.md)에서 가정했던 `Desc3` 와 `EvalCof` 를 각각
`Correspondence.descent` 와 `Correspondence.evalCof` 에서 증명했다.

## 대응 대상

- 항은 googology-lean의 `Term.exbOT.State` 이다. $`\Omega_1`$ 미만의 모든 표준항이며 $`0`$ 을 포함한다.
- 행렬은 [trio.State](Inverse.lean#L146) 이다. ytosk의 `Std` 를 만족하며 끝점 `SRO` 를 제외한 모든 표준 3행 행렬이고 빈 행렬을 포함한다.

`toTrio a` 는 항 $`a`$ 에 대응하는 행렬을 반환한다. 대응을 정하는 것은 ytosk의 평가 관계 `Val` 이다.
역방향의 `toPsi M` 는 행렬 $`M`$ 을 평가해 항의 구문을 googology-lean 쪽으로 옮긴다.

```lean
toTrio a = M ↔ Ytosk.Val M.1 (readTerm a.1)
```

이 동치가 `graph` 이고 `equivalence` 가 양쪽 사이의 전단사를 준다.
`toAll` 로 모든 3행 행렬의 체계에 매장해도 상은 위의 표준 행렬에 한정된다. 이것이 `image` 의 주장이다.

## Lean에서 사용하기

[빌드 방법](../README-ko.md#빌드-방법)에 따라 의존성을 배치한 뒤 저장소 루트에서 다음을 실행한다.

```sh
cd ebp2bms/lean
lake build Inverse.Correspondence
```

```lean
import Inverse.Correspondence
open Ytosk.Inverse Ytosk.Inverse.Correspondence

#eval (toTrio (Witness.num 3)).1
#eval (toTrio Witness.low).1
#eval (toTrio Witness.high).1
#eval (toPsi Witness.highM).1 == Witness.high.1

#check equivalence
#check matrix_rank
#print axioms rank
#print axioms cofinal
```

처음 세 예는 $`3,\omega,\psi_0(\Omega_\omega)`$ 이며 순서대로 다음 행렬을 얻는다. 마지막 대조의 결과는 `true` 이다.

```text
(000)(000)(000)
(000)(100)
(000)(111)
```

`toTrio` 는 [search](Inverse.lean#L942) 의 탐색 한도를 1부터 순서대로 늘린다.
어떤 유한한 한도에서 반드시 성공하고 실패할 때마다 성공까지 남은 최소 횟수가 줄어든다.
이 양은 종료성 증명에만 사용한다. 큰 항의 경우 계산 시간이 길어진다.
[Python 구현](../inverse.py)은 접두사도 사용하는 별도의 구현이며, 이 종료성 증명은 Lean 구현을 대상으로 한다.

## 증명한 성질

| 성질 | 항에서 행렬로 | 행렬에서 항으로 |
|---|---|---|
| 왕복하면 원래대로 돌아옴 | `toPsi_toTrio` | `toTrio_toPsi` |
| 항의 순서와 행렬의 사전식 순서가 일치 | `order` | `order` 및 왕복 |
| 한 번 이상의 유한 번 전개로 도달하는 관계가 일치 | `reach` | `reverse_reach` |
| 공종성 | `cofinal` | `reverse_cofinal` |
| 순위와 항의 서숫값이 일치 | `rank_eq_val` | `matrix_rank` |
| 한 번의 전개 보존에 대한 반례 | `not_one_step` | `reverse_not_one_step` |
| googology-lean의 `TransGoals` | `standardGoals` | `reverseGoals` |

항 $`a`$ 의 상에서 한 번 전개해 $`N`$ 을 얻었다고 하자. `cofinal` 는 $`a`$ 를 한 번 전개한 결과 $`b`$ 를 골라
그 상에서 0번 이상 전개하여 $`N`$ 에 도달할 수 있음을 보장한다. [순위에 관한 설명](../../rank.md)도 참조하라.

한 단계 보존에는 양방향 모두 반례가 있다. $`\psi_0(\Omega_\omega)[0]=\omega`$ 에 대해 대응하는 행렬 사이에는 최소 두 단계가 필요하다.
역방향에서는 $`(000)(111)`$ 을 복사 횟수 0으로 전개하면 빈 행렬이 되지만 $`\psi_0(\Omega_\omega)`$ 을 한 번 전개해 얻을 수 있는 항 중에 $`0`$ 은 없다.
따라서 첨자 변경을 통한 전개와의 가환성도 어느 방향에서도 성립하지 않는다.

## 증명의 마지막 귀납법

[Forest.Complete](Inverse/Forest.lean#L459) 는 평가 관계를 거꾸로 따라가는 전사가 존재하고 모든 항에서 순위가 일치한다는 명제이다.
[마지막 비교로의 귀착](Inverse/VaultReturnLayerConflict.lean)과
[layered_descent](Inverse/VaultReturnLayerDescent.lean) 에서 이 결과를 얻는다.

1. 반례를 가정하고 [처음으로 열이 다른 위치를 포함하는 가지](Inverse/VaultReturnLayerEdge.lean)로 좁힌다.
2. [비교를 시작](Inverse/VaultReturnLayerStart.lean)하고 조건을 만족하는 마지막 노드를 택한다.
3. 그곳에서 왼쪽 자식 값의 수열이 사전식으로 더 큼을 [Core.win](Inverse/VaultReturnLayerBump.lean) 로 보인다.
   반대의 경우 [출력](Inverse/VaultReturnLayerPair.lean) 또는 [첨자](Inverse/VaultReturnLayerWeight.lean)의 변화를 추적하면 더 뒤의 노드를 얻는다.
4. 그 노드를 출발점으로 삼아 [짧은 접두사 모두에서 비교 조건을 재구성](Inverse/VaultReturnLayerInner.lean)한다.
   이로써 더 작은 평가 호출 순위에서 같은 반례를 얻으므로 귀납 가정에 모순이다.

여기서 감소하는 것은 행렬 내부의 평가 호출에 붙인 자연수 순위다.
`matrix_rank` 의 좌변은 행렬 전체의 전개 관계로 정해지는 서수 순위다.

[rank_inverse_iff](Inverse.lean#L779) 의 정방향을 사용하면 `Complete` 에서 감소성과 공종성이 따른다.
공개 정리의 `#print axioms` 로 확인한 의존 공리는 `propext`, `Classical.choice`, `Quot.sound` 의 세 가지다.
