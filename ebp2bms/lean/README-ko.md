[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 번역 사상의 Lean 코드

[번역 사상](../README-ko.md) · [수학적 증명](../README-ko.md#주요-정리) · [증명의 구성과 계산 예시](Correspondence-ko.md) · [Python 구현](../python/README-ko.md)

진입점은 [Inverse/Correspondence.lean](Inverse/Correspondence.lean) 이다. 이름공간은 `Ytosk.Inverse.Correspondence` 이다.
가산 표준항에서 표준 트리오 수열로는 `toTrio` 를, 역방향으로는 `toPsi` 를 사용한다.

```lean
import Inverse.Correspondence
open Ytosk.Inverse Ytosk.Inverse.Correspondence

#eval (toTrio (Witness.num 3)).1
#eval (toTrio Witness.low).1
#eval (toTrio Witness.high).1
#eval (toPsi Witness.highM).1 == Witness.high.1

#check graph
#check equivalence
#check matrix_rank
#print axioms Ytosk.Inverse.Correspondence.complete
#print axioms rank_eq_val
```

차례로 $`3`$, $`\omega`$, $`\psi_0(\Omega_\omega)`$ 의 상을 계산하고 마지막에 역방향 결과를 대조한다.

```text
(000)(000)(000)
(000)(100)
(000)(111)
true
```

## 파일 안내

| 파일 | 역할 |
|---|---|
| [Inverse/Correspondence.lean](Inverse/Correspondence.lean#L14) | 사용자용 변환 함수와 별도 가정이 없는 주요 정리 |
| [Inverse.lean](Inverse.lean#L35) | 항 표현 사이의 변환, 전개 체계, 평가, 탐색, 개별 검사 |
| [Ytosk/Val.lean](../../Ytosk/lean/Ytosk/Val.lean#L37) | 열의 평가식과 의존 관계를 모은 `Ytosk.Val` |
| [Ytosk/Term.lean](../../Ytosk/lean/Ytosk/Term.lean) · [OT.lean](../../Ytosk/lean/Ytosk/OT.lean) | 항의 연산, 표준화, 표준형 판정 |
| [Ytosk/BMS.lean](../../Ytosk/lean/Ytosk/BMS.lean#L24) · [Eval.lean](../../Ytosk/lean/Ytosk/Eval.lean#L45) | 행렬의 전개와 부모 계산 |
| [Inverse/Forest.lean](Inverse/Forest.lean#L459) | 전역에서 필요한 결론을 `Forest.Complete` 로 정리 |
| [Inverse/VaultReturnLayerDescent.lean](Inverse/VaultReturnLayerDescent.lean#L14) | 마지막 귀납법과 `full_correspondence` |

[기존 진입점](Inverse.lean#L610)의 `goals` 와 `goalsAll` 는 `Desc3` 와 `EvalCof` 를 인수로 받는다.
현재는 [descent와 evalCof](Inverse/Correspondence.lean#L17-L18)가 둘 다 증명한다.
구체적으로는 `full_correspondence` 에 [rank_inverse_iff](Inverse.lean#L779) 의 정방향을 적용한다.
끝점을 포함한 종료성으로의 귀착은 [terminates_of_desc3](../../Ytosk/lean/Ytosk/V3Top.lean#L611) 에서 확인할 수 있다.

## 주요 정리

| 수학적 설명 | 대응하는 선언 |
|---|---|
| [평가의 감소성과 공종성](../proof/ko/complete.md) | [descent, evalCof](Inverse/Correspondence.lean#L17) |
| [탐색의 종료성과 정확성](../proof/ko/graph.md) | [run, toTrio, graph](Inverse/Correspondence.lean#L35) |
| [전단사](../proof/ko/equivalence.md) | [bijective, toPsi, toPsi_toTrio, toTrio_toPsi, equivalence](Inverse/Correspondence.lean#L57) |
| [상](../proof/ko/image.md) | [image](Inverse/Correspondence.lean#L182) |
| [순서](../proof/ko/order.md) | [order](Inverse/Correspondence.lean#L85) |
| [도달 관계](../proof/ko/reach.md) | [reach, reverse_reach](Inverse/Correspondence.lean#L81) |
| [양방향 공종성](../proof/ko/cofinal.md) | [cofinal, reverse_cofinal](Inverse/Correspondence.lean#L101) |
| [순위](../proof/ko/rank.md) | [rank, rank_eq_val, matrix_rank](Inverse/Correspondence.lean#L115) |
| [한 단계에 대한 반례](../proof/ko/not_one_step.md) | [not_one_step, reverse_not_one_step](Inverse/Correspondence.lean#L127) |

## googology-lean의 7개 항목

[TransGoals](https://github.com/koteitan/googology-lean/blob/main/Googology/Goals/Basic.lean) 의 결과는
[standardGoals](Inverse/Correspondence.lean#L150), [reverseGoals](Inverse/Correspondence.lean#L156), [allGoals](Inverse/Correspondence.lean#L187) 에 정리되어 있다.

| 항목 | 가산 표준항에서 표준 행렬로 | 표준 행렬에서 가산 표준항으로 | 가산 표준항에서 세 행 행렬 전체로 |
|---|---|---|---|
| 사상 | `toTrio` | `toPsi` | `toAll` |
| 한 번의 전개 보존 | 반례 있음 | 반례 있음 | 반례 있음 |
| 전개와의 가환성 | 반례 있음 | 반례 있음 | 반례 있음 |
| 단사성 | 증명 완료 | 증명 완료 | 증명 완료 |
| 전사성 | 증명 완료 | 증명 완료 | 끝점에 원상이 없음 |
| 공종성 | 증명 완료 | 증명 완료 | 증명 완료 |
| 순위 보존 | 증명 완료 | 증명 완료 | 증명 완료 |

## 다른 형식화와의 연결

- [read_lt와 read_ot](Inverse.lean#L51)는 `googology-lean` 와 `Ytosk` 의 항 순서 및 표준성을 대조한다.
- [bm4_wf와 bm4_rank](Inverse.lean#L227)는 `googology-lean` 에서 행렬의 정초성과 순위를 이용한다.
  복사 횟수 $`n+1`$ 는 `bmsAllL 2` 의 첨자 $`n`$ 에 대응한다. 복사 횟수 $`0`$ 으로 얻는 접두사에는 끝부분을 반복하여 삭제하면 도달할 수 있다.
- [Witness](Inverse.lean#L386) 는 반례의 두 행렬을, [자연수의 예](Inverse.lean#L684)는 영열을 나열한 행렬을 다룬다.
- [search](Inverse.lean#L931) 는 한도를 둔 탐색이다. 성공 시 정확성은 `search_sound`, 단사성은 `search_injective`, 한도를 늘려도 성공이 유지됨은 `searchFrom_mono`, 성공하는 한도의 존재는 `search_total` 에서 확인할 수 있다.

## 빌드 및 개별 변환 결과 검사

[빌드 방법](../README-ko.md#빌드-방법)에 따라 주요 정리를 빌드한다.
각 변환 결과를 검사하려면 `trio/` 에서 [증명 생성기](../python/certificate.py)를 실행하고 생성한 파일을 Lean으로 검사한다.

```sh
python3 -m ebp2bms.python.certificate 'psi(W_w)' > /tmp/YtoskExample.lean
cd ebp2bms/lean
lake env lean /tmp/YtoskExample.lean
```

[evaluate_val](Inverse.lean#L882) 는 열 개수의 $`2`$ 배만큼 반복하면 평가할 수 있음을 보장한다.
[checkTrace_iff](Inverse.lean#L901) 는 올바른 대응에는 검사를 통과하는 전개 절차가 존재한다는 사실도 보인다.
검사 대상은 개별 전개 절차, 표준성, 평가값이다. Python 탐색 전체의 종료성이나 문자열 분석은 포함되지 않는다.
큰 식에서는 계산량 한도에 도달할 수 있으므로 검사 종료 코드가 `0` 인지 확인한다.
