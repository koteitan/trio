[← Back](../README.md) | [Chinese (Simplified)](Crown-zh-Hans.md) | [Chinese (Traditional)](Crown-zh-Hant.md) | [English](Crown.md) | [Japanese](Crown-ja.md) | [Korean](Crown-ko.md)

# Q 210 321 310 420 530까지의 순위 보존

[지난 구간](Spire-ko.md) | [순위와 역변환](CrownCut.lean) | [전체 분할](OmegaPartition-ko.md)

세 자리로 열 하나를 나타낸다. 앞과 같은 약기를 쓴다.

    Q = 000 111 210 210 110 221 320 300 411 510 510
    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    V(x) = psi_0(A + psi_1(B + x))

| 상단 | 평가값 |
|---|---|
| Q 210 320 430 (지난번) | V(psi_1(W_3)) |
| Q 210 321 | V(psi_1(W_w)) |
| Q 210 321 310 420 530 | V(psi_1(W_w + psi_1(W_3))) |

마지막 행 이하의 **모든 표준 행렬**에서 순위 보존을 증명했다. Lean에서는 `Inverse.CrownCut` 를 import하고 `Ytosk.Inverse.Crown.Bound` 의 정리를 쓴다.

- `rank_all` 는 행렬의 순위와 평가값이 나타내는 서수의 일치를 준다.
- `search_iff` 는 상단의 값 이하인 가산 표준항에 대해 SRO에서의 탐색과 구간의 역변환이 같은 행렬을 반환함을 보인다.
- `locate_iff_rank` 는 접두사 탐색의 성공과 순위의 일치를 연결한다. `onto` 와 `cofinal` 는 이 구간의 전사성과 공종성을 준다.
- `extends_segment` 에 의해 지난 역변환이 반환한 행렬은 바뀌지 않는다.

## Q 210 321의 기본열

G = Q 210 321이라 하자. [expand_limit](CrownGeneral.lean) 에 의하면 G[n]은 Q에 (2+j,1+j,0)을 j = 0부터 n-1까지 차례로 붙인 행렬이다.

| n | G[n] | evaluate(G[n]) | evaluate(G)[n] |
|---|---|---|---|
| 0 | Q | V(0) | V(psi_1(1)) |
| 1 | Q 210 | V(W_1) | V(psi_1(W_1)) |
| 2 | Q 210 320 | V(psi_1(W_2)) | V(psi_1(W_2)) |
| 3 | Q 210 320 430 | V(psi_1(W_3)) | V(psi_1(W_3)) |
| 4 | Q 210 320 430 540 | V(psi_1(W_4)) | V(psi_1(W_4)) |

[exact_indices](CrownLimit.lean) 는 양변이 일치할 필요충분조건이 n >= 2임을 보인다. 순위 증명에는 n+2번째 전개 결과를 쓴다. 첫 두 항을 제외해도 임의의 기본열 항의 상계가 되는 전개 결과가 남는다.

또 H = G 310 420 530이라 하면 H[n]은 G 310에 (4+j,2,0)을 n개 붙인 행렬이다. 이쪽은 [Upper.step_eval](CrownUpper.lean) 에 의해 n = 0부터 모든 n에 대해 양변이 일치한다.

## 어떤 표준화를 다룰 수 있는가

지난번에는 Q 210 아래 나타나는 양의 유한 첨자의 트리를 그대로 항으로 읽고 표준항이 된다고 가정했다. 예를 들어 Q 210 320 430에서는 psi_1(psi_2(W_3))을 psi_1(W_3)으로 바꾸는 별도 증명이 필요했다.

이번 [forest_rank](CrownCut.lean) 는 Q 210 M이 표준 행렬이고 `Normal.Body (Levels.idx 0) 3 M x` 가 성립하며 V(psi_1(x))가 표준항일 때 쓸 수 있다. Body는 트리 내부의 표준화 과정을 기록한다. [normalized](CrownGeneral.lean) 는 표준화 후 인수 x에 대한 정초 귀납법으로 이를 다룬다. 각 단계에서 끝부분을 여섯 경우로 나누어 [복제와 양의 첨자의 대각화](CrownActive.lean), [첨자 0의 대각화](CrownBranch.lean), [가산 극한의 전개](CrownSolve.lean) 등으로 귀착한다. 이로써 위 표의 계단을 임의 길이까지 다룰 수 있다.

321 뒤에 대해서는 [Tail.fill](CrownTail.lean) 가 증명된 가산항의 행렬을 들어 올려 연결하는 경우를 다룬다. [extend](CrownStage.lean) 는 이 결과를 사용해 깊이 3의 `Spire.Universal` 가 성립하는 숲을 연결하는 경우로 확장한다.

## 남은 범위

[crown_partition](CrownCut.lean) 에 의해 `First` 의 나머지는 H 초과 000 111 210 310 이하이다. SRO 미만 전역을 다루려면 그 너머의 구간에 대한 증명도 필요하다.
