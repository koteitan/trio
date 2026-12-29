[← Back](../README.md) | [Chinese (Simplified)](Weak-zh-Hans.md) | [Chinese (Traditional)](Weak-zh-Hant.md) | [English](Weak.md) | [Japanese](Weak-ja.md) | [Korean](Weak-ko.md)

# ytosk의 평가와 BMS 순위가 일치하는 범위

[다음 구간](Grove-ko.md) | [앞 구간](Fan-ko.md) | [탐색의 정확성](Locate-ko.md) | [구간 증명](WeakFaceCut.lean) | [전역 목표](Forest.lean)

## 증명한 구간

열을 세 자리로 쓴다. w를 omega, W_i를 psi_i(0), +를 서수의 합이라 하자.

    F = 000 111 210 200
    R = 110 221 320 300
    C = F R 210
    D = F R 210 300
    t = psi_w(W_w + 1)
    v = psi_0(t + psi_1(t + W_1))
    u = psi_0(t + psi_1(t + psi_1(1)))

[Stairs.run_iff](WeakFaceCut.lean) 는 0부터 u까지 전체 구간에 대해 구간용 역함수가 M을 반환하는 것과 M이 D 이하의 표준 행렬이며 입력 항을 ytosk의 Val로 나타내는 것이 동치임을 보인다. 양 끝을 포함한다.

- Stairs.rank_val은 이 구간에서 입력 항의 Term.val과 출력 행렬의 bmsAllL 2에 의한 순위가 같음을 보인다.
- Stairs.locate_iff_rank는 입력 항이 u 이하이거나 후보 행렬이 D 이하면 접두사 탐색이 그 행렬을 반환하는 것과 순위 일치가 동치임을 보인다.
- Stairs.steps와 Stairs.fs_eq에 의해 임의의 k에 대해 D[k]의 값은 u[k]가 된다.

## 열을 반복하는 경우

자연수 k, n에 대해 다음 행렬과 항이 대응한다. 열 오른쪽의 ^는 그 열을 지정한 횟수만큼 나열함을 나타낸다.

    M(k,n) = F R 210^k 200^n
    a(k,n) = psi_0(t + psi_1(t + W_1 * k + n))

Stairs.point_tree는 평가와 모든 전개 결과에 관한 증명을 준다. Stairs.point_run은 a(k,n)을 접두사 탐색에 전달하면 M(k,n)을 얻음을 보인다. M(k,n)은 모두 D보다 작다. D[k]는 M(k,0)이다.

[WeakSeries](WeakSeries.lean) 에서는 끝이 200일 때 바로 앞의 깊이 1에서 시작하는 부분이 반복된다는 사실을 이용한다. 예를 들어 [Repeat.line_value](WeakSeriesCut.lean) 에서는 M(1,1)의 제j전개가 F 뒤에 R 210을 j번 나열한 것이며 값은 a(1,1)[j]가 된다.

[WeakFace](WeakFace.lean) 와 [WeakFaceRead](WeakFaceRead.lean) 는 뒤따르는 열에 의해 첫 부분의 해석이 바뀌지 않는 조건을 준다. [WeakFaceLevel](WeakFaceLevel.lean) 는 200의 추가를, [WeakFaceBuild](WeakFaceBuild.lean) 는 210의 추가를 다룬다. [WeakFaceStandard](WeakFaceStandard.lean) 와 [WeakFaceOrigin](WeakFaceOrigin.lean) 에서 필요한 표준성을 증명한다.

## 중간의 상단 C

[Quad.run_iff](WeakQuadCut.lean) 는 구간용 역함수가 M을 반환하는 것과
M이 C 이하의 표준 행렬이며 입력 항을 ytosk의 Val로 나타내는 것이 동치임을 보인다.
상단 C의 값은 v다. 0과 v도 포함한다.

- Quad.rank_val은 이 구간에서 입력 항의 Term.val과 출력 행렬의 bmsAllL 2에 의한 순위가 같음을 보인다.
- Quad.locate_iff_rank는 SRO에서 시작하는 접두사 탐색에도 적용할 수 있다. 입력 항이 v 이하이거나 후보 행렬 M이 C 이하면 M의 열 개수에서 정한 횟수로 M을 반환하는 것과 순위 일치가 동치다.
- Quad.line_value는 모든 자연수 n에 대해 C[n+1]의 값이 v[n]과 같음을 보인다. C[0]은 빈 행렬이다.

## 전개와 기본열을 대응시키는 방법

[WeakRoot](WeakRoot.lean) 와 [WeakGraft](WeakGraft.lean) 에서는 뿌리가 하나인 행렬 P에서
뿌리의 자식들의 기여를 더한 항 Snoc.arg P와 정규화 후의 psi_0의 인수 b를 구별한다.
중간항에 대해서는 [WeakForm](WeakForm.lean) 의 Form을 사용한다.
[WeakNormalize](WeakNormalize.lean) 에서 모든 항 x에 대해 Form (sf x)와 sf (sf x) = sf x를 증명했다.
최종값의 표준성은 isOT로 확인한다.

1. [WeakQuad](WeakQuad.lean) 에서 P R의 제n전개가 P 110 뒤에 221 320을 n번 나열한 행렬임을 보인다. 각 전개의 값을 기본열과 비교하여 P R의 값이 psi_0(b + psi_1(t))가 되는 조건을 증명한다.
2. [WeakQuadTail](WeakQuadTail.lean) 에서는 P R 끝에 행렬 D의 각 열의 첫 성분을 2 늘린 것을 붙인다. D의 값을 x라 하면 조건을 만족할 때의 값은 f_b(x) = psi_0(b + psi_1(t + x))이다. [WeakQuadBuild](WeakQuadBuild.lean) 의 Tail.build에는 붙인 행렬의 표준성, 항의 대소 조건, P와 D의 증명이 필요하다.
3. [WeakQuadEnd](WeakQuadEnd.lean) 에서 P R 210의 제n전개 값이 0에 f_b를 n번 적용한 항임을 보인다. 제n+1전개를 만들 때는 앞 단계의 행렬을 단계 2의 D로 쓴다. P = F이면 b = t가 되고 모든 조건을 증명할 수 있다.

## 전역에서 남은 문제

[Forest.Complete](Forest.lean) 는 모든 가산 표준항을 대상으로 한 역함수의 존재, 전사성, 순위 보존을 모은 명제다. 전역에서는 아직 증명하지 않았다.

[WeakInsertRank](WeakInsertRank.lean) 는 순위가 eps(a)인 행렬 뒤에 110과 위의 방법으로 옮긴 D를 붙이면 정리의 표준성과 모양 조건 아래서 순위가 eps(a + w^rank(D))가 됨을 보인다. eps는 엡실론 수의 열거 함수다.
[WeakZeta](WeakZeta.lean) 는 이를 반복하고 110 210을 추가하여 직전 순위를 초과하는 최소 eps 고정점을 얻는 조건을 보인다.
Cap.zeta_iff에 의해 더 작은 행렬의 증명을 가정해도 된다면 F보다 크며 순위가 eps의 고정점들의 극한인 경우로 좁힐 수 있다.

[WeakBlocks](WeakBlocks.lean) 와 [WeakQuadStandard](WeakQuadStandard.lean) 는 같은 전역 목표를 행렬의 모양으로 좁힌다.
Quad.bounds_iff에서 남는 것은 더 작은 모든 행렬이 증명되었고 Blocks.Pending Quad.rule을 만족하는 행렬 M에 대해 다음을 보이는 것이다.

    isOT (evaluate M) = true
    임의의 k에 대해 어떤 n >= k+2가 존재하여
    (evaluate M)[k] <= evaluate (M[n]) < evaluate M

우변의 조건은 [Remaining.At](Remaining.lean) 이다. 전개 번호의 일치는 요구하지 않는다.


[WeakHigher](WeakHigher.lean) 와 [WeakFaceCut](WeakFaceCut.lean) 에 의해 모든 k, n의 결과를 동시에 사용할 수 있다. Stairs.bounds_iff에서는 위 조건을 조사할 대상을 Stairs.PendingAll로 좁혔다. 이는 R 210^k 200^n의 모든 조합에 대해 Blocks.Pending을 만족한다는 뜻이다. Stairs.complete_above에 따르면 더 작은 모든 행렬이 이미 증명된 경우, 나아가 D보다 큰 것에 대해서만 평가값이 표준항이 됨과 순위 일치를 보이면 전역 증명이 완성된다.
