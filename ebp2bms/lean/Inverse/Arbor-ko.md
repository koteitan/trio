[← Back](../README.md) | [Chinese (Simplified)](Arbor-zh-Hans.md) | [Chinese (Traditional)](Arbor-zh-Hant.md) | [English](Arbor.md) | [Japanese](Arbor-ja.md) | [Korean](Arbor-ko.md)

# 000 111 210 210 110 221 320까지의 순위 보존

[앞 구간](Arch-ko.md) | [이번에 해결한 조건](Canopy-ko.md) | [전체 구간 정리](ArborFinal.lean) | [다음 구간](OmegaPartition-ko.md)

[Canopy](Canopy-ko.md) 에 마지막으로 남았던 조건 `Tails` 를 [ArborTop.lean](ArborTop.lean) 에서 증명했다.
이로써 아래 표의 각 행에서 왼쪽 행렬 이하의 **모든 표준 행렬**과 오른쪽 항 이하의 **모든 가산 표준항** 사이의 대응을 얻었다.
w는 omega, W_i = psi_i(0), U(x) = psi_w(x)라 하자.

| 행렬의 상단 | 항의 상단 | 증명 |
|---|---|---|
| 000 111 210 200 200 | psi_0(U(W_w + 2)) | [ArchCut](ArchCut.lean) |
| 000 111 210 210 | psi_0(U(W_w + W_1)) | [ArborCut](ArborCut.lean) |
| 000 111 210 210 110 221 320 | psi_0(U(W_w + W_1) + psi_1(U(W_2))) | [ArborFinal](ArborFinal.lean) |

## 변환과 순위

Lean에서는 `Inverse.ArborFinal` 를 import하고 `Ytosk.Inverse.Canopy.Larger` 를 사용한다.
아래는 모두 [ArborFinal.lean](ArborFinal.lean) 에 있다. 전역 가정 `Desc3` 와 `EvalCof` 는 사용하지 않는다.

| 이름 | 내용 |
|---|---|
| `formula`, `run_top` | 상단 항의 식과 그 변환 결과 |
| `segment_domain`, `run_iff` | 구간용 역함수 `segment.run?` 의 정의역 및 ytosk의 `Val` 에 의한 출력의 특성화 |
| `rank_all` | 각 행렬의 평가값은 표준항이며 그 서수는 행렬 자체의 순위와 같다 |
| `rank_val` | 변환 결과를 googology-lean의 `bmsAllL 2` 에 매장했을 때의 순위는 입력의 `Term.val` 과 같다 |
| `succeeds`, `search_iff` | SRO에서 시작하는 `search` 는 탐색 횟수가 충분하면 성공하며 구간용 역함수와 일치한다 |
| `locate_iff_rank` | 접두사 탐색 `Locate.run` 가 후보 행렬을 반환하는 것과 순위가 일치하는 것이 동치다. 입력이나 후보 중 적어도 하나가 구간 안에 있으면 된다 |
| `cofinal` | 출력 행렬의 임의의 한 단계 전개 결과에 대해 입력의 한 단계 전개 결과를 골라 그 변환 결과에서 행렬 쪽 전개 결과에 유한 번 만에 도달할 수 있다. 0번도 허용한다 |
| `onto` | 구간 안의 각 표준 행렬에는 접두사 탐색에 대한 원상이 있다 |

같은 번호의 한 단계 전개가 항상 일치한다고 주장하지는 않는다. [마지막 인수가 1인 예](CanopyExact.lean)에서는 평가값이 이웃한 기본열 항 사이에 놓인다.
앞서 다룬 합의 직접 변환 `Canopy.run?` 에 대해서도 [direct_rank와 direct_locate](ArborCut.lean)로 순위 보존과 접두사 탐색과의 일치를 보였다. 전체 구간의 진입점은 `Canopy.Larger.segment.run?` 이다.

## Tails의 증명

각 M_i는 비어 있지 않은 표준 행렬이며 전개 트리의 증명과 값 x_i가 주어져 있다고 하자. lift2는 모든 열의 제1성분에 2를 더하는 연산이다.

    P = 000 (111 210 lift2(M_1)) ... (111 210 lift2(M_k))
    A = U(W_w + x_1) + ... + U(W_w + x_k)

psi_0(A)는 표준항이라 하자. R = U(W_w)라 놓는다. n >= 0일 때 다음 두 행의 차이가 중요하다.

| 행렬 | ytosk의 값 |
|---|---|
| P (111 210)^(n+1) | psi_0(A + R*n + U(W_1)) |
| P (111 210)^(n+1) 111 | psi_0(A + R*(n+1)) |

마지막 111은 바로 앞의 210이 기여하는 값을 바꾼다. 이를 이용하면 블록 내부가 사라질 때도 기본열에 대응하는 행렬을 만들 수 있다.
이전의 [Arch](Arch-ko.md) 는 M_i가 모두 000인 경우를 다뤘다.

1. [ArborBase](ArborBase.lean) 와 [ArborPath](ArborPath.lean) 에서 앞부분을 임의의 블록 수열로 확장하여 복사와 열의 평가를 증명했다.
2. [ArborFocus](ArborFocus.lean) 의 `blocks_end` 는 마지막 M_i가 후속수인지 극한수인지에 따라 경우를 나눈다. 후속수에서 내부가 사라질 때는 위 표의 둘째 행을 쓴다. 극한수에서는 M_i 자체의 기본열을 쓴다. [ArborResolve](ArborResolve.lean) 는 이들을 내부 전개에 적용한다.
3. [ArborRows](ArborRows.lean) 와 [ArborDiagonal](ArborDiagonal.lean) 에서 P까지의 증명으로부터 P에 111 210을 임의의 양의 횟수만큼 연결한 행렬까지의 증명을 만들었다.
4. [ArborTop](ArborTop.lean) 의 `complete` 는 행렬의 도달 관계에 따른 정초 귀납법을 사용한다. P는 꼬리를 붙인 행렬보다 작으므로 앞 항목에서 필요한 P의 증명은 귀납 가정에서 얻는다. 이로써 `Tails` 가 따른다.
5. [ArborNext](ArborNext.lean) 의 `large_solved` 는 조건을 만족하는 큰 앞부분에 110 221 320을 붙인 경우를 다룬다. 이를 000 111 210 210에 적용해 마지막 행까지 확장했다.

## 남은 구간

[arbor_partition](ArborFinal.lean) 에 의해 [OmegaPartition](OmegaPartition-ko.md) 의 첫 구간에서 남은 부분을 다음 범위로 좁혔다.

    000 111 210 210 110 221 320 초과
    000 111 210 310 이하

그 상단의 값은 psi_0(U(U(W_1)))이다. 이보다 위의 구간도 남아 있으며 SRO 미만 전역에서의 순위 보존은 아직 증명되지 않았다.
