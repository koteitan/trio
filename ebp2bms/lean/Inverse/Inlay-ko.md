[← Back](../README.md) | [Chinese (Simplified)](Inlay-zh-Hans.md) | [Chinese (Traditional)](Inlay-zh-Hant.md) | [English](Inlay.md) | [Japanese](Inlay-ja.md) | [Korean](Inlay-ko.md)

# 000 111 210 210 110 221 320 300 411 510 510 210 310 400까지의 순위 보존

[앞 구간](Arbor-ko.md) | [전체 구간 정리](InlayCut.lean) | [남은 구간의 분할](OmegaPartition-ko.md)

행렬의 각 열을 세 자리로 쓰고 열의 연결을 공백으로 나타낸다. 다음 표 각 행에서 왼쪽 행렬 이하의 모든 표준 행렬과 오른쪽 항 이하의 모든 가산 표준항이 대응한다.

    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    P = 000 111 210 210
    Q = P 110 221 320 300 411 510 510

| 행렬의 상단 | 항의 상단 |
|---|---|
| P | C |
| P 110 221 320(지난번) | psi_0(A + psi_1(U(W_2))) |
| Q | psi_0(A + psi_1(B)) |
| Q 210 | psi_0(A + psi_1(B + W_1)) |
| Q 210 310 | psi_0(A + psi_1(B + psi_1(W_1))) |
| Q 210 310 400(이번) | psi_0(A + psi_1(B + psi_1(psi_1(1)))) |

## 상단에서의 전개

마지막 행의 행렬을 R, 대응하는 항을 t라 하자. [expand_roof와 eval_expand](InlayCut.lean)는 모든 자연수 n에 대해 다음 두 식을 증명한다.

    R[n] = Q 210 (310을 n개)
    evaluate(R[n]) = t[n] = psi_0(A + psi_1(B + psi_1(W_1 * n)))

예를 들어 R[0]은 Q 210, R[1]은 Q 210 310, R[2]는 Q 210 310 310이다.
이 첨자별 일치를 증명한 곳은 상단 R이다. 전체 구간에 대해서는 아래의 공종성을 사용한다.

## 변환의 성질

`Inverse.InlayCut` 를 import하고 `Ytosk.Inverse.Inlay.Bound` 의 정리를 쓴다.
전역에서의 감소성이나 공종성 가정은 필요 없다.

| 정리 | 내용 |
|---|---|
| `rank_all`, `rank_val` | 각 행렬의 순위와 평가값이 나타내는 서수가 일치한다. 역변환 출력을 googology-lean의 `bmsAllL 2` 에 매장해도 입력의 순위를 보존한다 |
| `run_iff`, `extends_segment` | 구간 내 역변환을 ytosk의 `Val` 로 특성화한다. 이전 구간의 출력은 변하지 않는다 |
| `search_iff`, `agrees` | SRO에서의 탐색은 횟수가 충분하면 성공하고 그 뒤에도 같은 행렬을 반환한다 |
| `locate_iff_rank` | 입력 항이나 후보 행렬 중 적어도 하나가 구간 안에 있으면 접두사 탐색이 그 후보를 반환하는 것과 순위 일치가 동치다 |
| `onto`, `cofinal` | 각 행렬에 원상이 있다. 출력 행렬의 임의의 한 단계 전개 결과에 입력 항의 한 단계 전개 결과를 골라 변환한 행렬에서 0번 이상 전개하여 도달할 수 있다 |

## 증명의 구성

1. [InlayStep](InlayStep.lean) 에서는 P를 3단계 들어 올린 300 411 510 510을 다룬다. 인수가 C보다 작으면 앞 구간의 증명을 쓸 수 있다. C 자체는 그 기본열을 통해 다룬다.
2. [InlayClose](InlayClose.lean) 의 `Front.close` 는 증명된 행렬을 2단계 들어 올려 끝에 추가한다. [InlayLimit](InlayLimit.lean) 의 `diagonal` 는 그 추가를 반복하여 얻은 기본열에서 상단의 대응을 이끌어 낸다.
3. [InlayBranch](InlayBranch.lean) 의 `add_all` 는 210 아래에서 이미 읽을 수 있는 부분에 임의의 증명된 행렬을 3단계 들어 올려 추가한다. 후속수이면 바로 앞 행렬을 포함하는 블록을 복제한다. 극한이면 인수의 기본열 항을 써서 행렬의 전개 결과를 위에서 덮는다.
4. [InlayRun](InlayRun.lean) 의 `extend` 는 310을 하나 추가한 뒤에도 같은 구성을 쓸 수 있음을 보인다. [InlayEnd](InlayEnd.lean) 의 `all_rows` 와 `end_closed` 가 임의 개수의 310과 그 극한을 다룬다.

## 남은 범위

[inlay_partition](InlayCut.lean) 에 의해 [첫 구간 First](OmegaPartition-ko.md)에서는 R 초과 000 111 210 310 이하의 부분이 남는다. 후자의 값은 psi_0(U(U(W_1)))이다. 더 위의 구간과 SRO 미만 전역에서의 순위 보존도 아직 증명되지 않았다.
