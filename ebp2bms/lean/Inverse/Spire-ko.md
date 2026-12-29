[← Back](../README.md) | [Chinese (Simplified)](Spire-zh-Hans.md) | [Chinese (Traditional)](Spire-zh-Hant.md) | [English](Spire.md) | [Japanese](Spire-ja.md) | [Korean](Spire-ko.md)

# 000 111 210 210 110 221 320 300 411 510 510 210 320 430까지의 순위 보존

[지난 구간](Inlay-ko.md) | [순위와 역변환](SpireCut.lean) | [남은 구간의 분할](OmegaPartition-ko.md)

지난번과 같이 세 자리로 열 하나를 나타낸다. 다음 약기를 사용한다.

    Q = 000 111 210 210 110 221 320 300 411 510 510
    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    V(x) = psi_0(A + psi_1(B + x))

| 행렬의 상단 | 대응하는 항 | 증명 |
|---|---|---|
| Q 210 310 400 | V(psi_1(psi_1(1))) | [지난번](InlayCut.lean) |
| Q 210 320 | V(psi_1(W_2)) | [SpirePair](SpirePair.lean) |
| Q 210 320 430 | V(psi_1(W_3)) | [SpireTriple](SpireTriple.lean) |

마지막 행의 상단을 포함하여 그 이하의 모든 표준 행렬에서 순위 보존을 증명했다.
대응하는 항 이하의 모든 가산 표준항에 대해 SRO에서의 탐색과 접두사 탐색의 정확성, 전사성, 공종성도 얻는다.
Lean에서는 `Inverse.SpireCut` 를 import하고 `Ytosk.Inverse.Spire.Bound` 를 쓴다.
주요 정리는 `rank_all`, `rank_val`, `search_iff`, `locate_iff_rank`, `onto`, `cofinal` 이다.

## 두 상단에서의 전개

| n | (Q 210 320)[n] | (Q 210 320 430)[n] |
|---|---|---|
| 0 | Q | Q 210 |
| 1 | Q 210 | Q 210 320 |
| 2 | Q 210 310 | Q 210 320 420 |
| 3 | Q 210 310 410 | Q 210 320 420 520 |

왼쪽에서는 210부터 시작해 제2성분이 1인 열을 n개 나열한다. 오른쪽에서는 210 뒤에 320부터 시작해 제2성분이 2인 열을 n개 나열한다. 양쪽 모두 제1성분을 1씩 늘린다.

왼쪽 열에서는 **n+1개 복사본**이 항의 제n기본열 항에 대응한다. 오른쪽 열에서는 **n개 복사본**이 제n기본열 항에 대응한다.
[eval_child](SpirePair.lean) 와 [step_eval](SpireTriple.lean) 가 모든 자연수 n에 대해 다음 등식을 증명한다.

    evaluate((Q 210 320)[n+1])   = V(psi_1(W_2))[n]
    evaluate((Q 210 320 430)[n]) = V(psi_1(W_3))[n]

## 임의의 유한 첨자를 다루는 일반 정리

[forest_rank](SpireCut.lean) 는 구체적인 상단과 독립적으로 사용할 수 있다. 행렬 M과 항 x에 대해 다음 세 조건을 둔다.

1. `Levels.Word 3 M x` 가 성립한다. 이는 깊이 3부터 시작하는 양의 유한 첨자의 숲을 나타낸다. 잎에는 변환의 정확성이 증명된 가산항의 행렬도 깊이만큼 들어 올려 놓을 수 있다.
2. D = Q 210 M이 표준 행렬이다.
3. V(psi_1(x))가 표준항이다.

이때 D의 평가값은 V(psi_1(x))이며 그 서숫값은 D의 순위와 같다. 또한 D 이하의 모든 표준 행렬에서도 순위를 보존한다. 첨자의 크기나 중첩 깊이에 일률적인 상한은 두지 않는다.

증명의 핵심은 [finite_indices](SpireGeneral.lean) 이다. 항 순서의 정초성 `wf_OT` 를 쓴다. [SpirePath](SpirePath.lean) 에서 마지막 항을 따라가고 [SpireFactor](SpireFactor.lean) 에서 복제의 시작점과 끝점을 특정한다. 복제가 맨 앞의 210까지 돌아가면 같은 깊이에 여러 항이 놓인다. [SpireStage](SpireStage.lean) 의 `copies` 가 이 경우를 다룬다.

이번 상단에서는 열을 그대로 읽으면 안쪽에 psi_1(psi_2(W_3))이 나타나 조건 3을 만족하지 않는다. [triple_pre](SpireTriple.lean) 는 [Levels.normal](LevelNormal.lean) 를 써서 psi_1(W_3)으로 표준화한다. 전개 결과에는 위 일반 정리를 적용할 수 있다.

## 남은 범위

[spire_partition](SpireCut.lean) 에 의해 [First](OmegaPartition-ko.md) 에서 남는 부분은 Q 210 320 430 초과 000 111 210 310 이하이다. SRO 미만 전역 증명에는 더 위 구간도 필요하다.
