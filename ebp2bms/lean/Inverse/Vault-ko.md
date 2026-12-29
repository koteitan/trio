[← Back](../README.md) | [Chinese (Simplified)](Vault-zh-Hans.md) | [Chinese (Traditional)](Vault-zh-Hant.md) | [English](Vault.md) | [Japanese](Vault-ja.md) | [Korean](Vault-ko.md)

# Q 220 320까지의 순위 보존과 전역에서 남은 조건

[앞 구간](Crown-ko.md) | [순위와 역변환](VaultRiseCut.lean) | [전역에서 남은 조건](VaultIsolate.lean)

세 자리로 한 열을 나타낸다. 행렬의 순서는 표준 행렬의 사전식 순서로 정한다.

    Q = 000 111 210 210 110 221 320 300 411 510 510
    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    V(x) = psi_0(A + psi_1(B + x))

| 행렬 | ytosk의 평가값 |
|---|---|
| Q 210 321 310 420 530 (지난번) | V(psi_1(W_w + psi_1(W_3))) |
| Q 220 | V(W_2) |
| Q 220 310 300 | V(psi_2(W_1 + 1)) |
| Q 220 310 410 | V(psi_2(psi_1(W_1))) |
| Q 220 310 420 530 | V(psi_2(psi_1(W_3))) |
| Q 220 310 421 | V(psi_2(psi_1(W_w))) |
| Q 220 310 421 520 500 611 710 710 | V(psi_2(psi_1(B))) |
| Q 220 310 421 520 500 611 710 710 420 | V(psi_2(psi_1(B + W_2))) |
| Q 220 320 | V(psi_2(W_2)) |

마지막 행 이하의 **모든 표준 행렬**에서 순위가 일치한다. [VaultRiseCut](VaultRiseCut.lean) 의 이름공간은 Ytosk.Inverse.Vault.Replay.Rise다.

- rank_all은 순위 보존, onto는 접두사 탐색으로 모든 행렬을 얻을 수 있음, exact는 SRO에서의 탐색이 올바른 순위의 행렬을 반환함을 보인다.
- locate_iff_rank는 접두사 탐색의 성공과 순위의 일치를 연결한다. cofinal은 구간 내 공종성을 준다.
- Index.Strip.rise_partition은 [First](OmegaPartition-ko.md) 의 하단을 이번 상단까지 올린다.

## 모든 높이에서 성립하는 것

    R = 110 221 320 300 411 510 510 220 320
    D(k) = SRO[k+1]에 R을 붙인 것
    t(0) = 1
    t(i+1) = W_(t(i))

[eval과 unbounded_both](VaultRise.lean)에 의해 D(k)의 값은 V(W_2)의 바깥쪽 A를 t(k+2)로 바꾼 것이고 D(k)와 그 값은 각각의 전역에서 공종이 된다. 임의의 행렬과 항을 동시에 초과하는 k가 존재한다.

[exact_start와 exact_all](VaultMatch.lean)에서 M이 Q 220 320이거나 임의의 D(k)이면 다음이 성립함을 증명했다.

    evaluate(M[i]) = evaluate(M)[n]  <=>  i = n+1

전개 후의 복사본을 읽으면 J(x) = psi_1(B + psi_2(x))의 반복이 된다. [advance](VaultAdvance.lean) 는 복사본 안에 같은 유형의 구조가 더 있는 경우도 다룬다.

D(k)까지의 순위 보존에는 SRO[k+1] 미만에서의 순위 보존이 있으면 충분하다. 이것이 [no_first_failure](VaultRise.lean) 이다. 공종인 점열에서의 평가식만으로는 점 사이 모든 행렬의 순위 보존을 아직 도출하지 못했다.

## 높이 0에서 211 열을 한꺼번에 읽기

P는 000 111에서 시작해 211과 행렬을 한 쌍으로 하여 임의의 유한 번 이어 붙인다. 각 행렬은 제1성분을 3만큼 늘려 놓는다. 각 행렬과 그 값 x의 리스트 L은 Groups.Placed 0 L을 만족하고 평가 대상 전체는 표준 행렬이라 하자.

    s = w^(1 + w^x_1 + ... + w^x_r)
    H(x) = psi_0(psi_s(x))

| 행렬 M | 평가값 | evaluate(M[i]) = evaluate(M)[n]의 필요충분조건 |
|---|---|---|
| [P 200](VaultLast.lean) | H(1) | i = n |
| [P 210](VaultTagCopies.lean) | H(W_1) | i = n+1 |

200은 111부터의 부분을 가로로 나열한다. [argument](VaultTape.lean) 는 각 쌍의 리스트가 달라도 뿌리의 인수를 W_s의 합으로 읽는다. 210은 P를 깊이 2만큼씩 옮겨 겹친다. [insert](VaultTagLift.lean) 에 의해 한 장마다 H를 적용한다.

## 임의의 높이에서 211 묶음들을 건너뛴 뒤

P를 SRO[k]에 111과 위의 묶음들을 붙인 행렬로 바꾼다. L은 Groups.Placed k L을 만족하고 각 행에서 평가할 행렬은 표준이라 하자. s는 위와 같다.

    H = W_(W_(...W_s...))   (W를 k+1번 적용)
    b = 0  (k = 0), H  (k > 0)
    F(x) = psi_0(b + psi_s(x))

| 행렬 M | 평가값 | evaluate(M[i]) = evaluate(M)[n] |
|---|---|---|
| [P 111](VaultSlopeGap.lean) | psi_0(H + W_w) | 모든 i, n에서 성립하지 않음 |
| [P 200](VaultHighExact.lean) | F(1) | k = 0이면 i = n, k > 0이면 i = n+1일 때에 한함 |
| [P 210](VaultHighDiag.lean) | F(W_1) | k = 0이면 i = n+1일 때에 한함. k > 0이면 모든 i, n에서 성립하지 않음 |

일치하지 않아도 공종성을 증명할 수 있다. t = evaluate(M)이라 하면 모든 n에서 다음이 성립한다.

    P 111          t[n+1] < evaluate(M[n+2]) < t[n+2]
    P 210, k > 0   t[n]   < evaluate(M[n+2]) < t[n+1]

[111의 평가](VaultSlopeCap.lean)와 [210의 반복](VaultOrbit.lean)에서 따른다. 후자에서 M[n+1]의 값은 psi_0(H)에 F를 n번 적용한 것이 된다.

## 200 이하의 행렬 추출하기

제1성분에만 2를 더하는 연산을 lift라 하자. D = P ++ lift(M)이 표준이고 M이 000으로 시작한다고 하자. P 200과 P 210도 표준이라 하자.

- [Diag.earlier](VaultProjection.lean) 에 의해 M은 표준이며 어떤 n에서 rank(M) <= rank((P 210)[n+1]) < rank(D)이다.
- D보다 작은 행렬이 모두 검증되었다면 x = evaluate(M)에 대해 [x < F(x)](VaultOrbit.lean) 가 따른다. [insert](VaultForestRow.lean) 에 의해 evaluate(D) = F(x)가 된다. M의 뿌리 개수는 임의다.
- M이 두 열 이상일 때, 끝이 000이면 [evaluate(D[i]) = evaluate(D)[i]](VaultForestSucc.lean), 그 외에는 [evaluate(D[i]) = F(evaluate(M[i]))](VaultForestLimit.lean)이 모든 i > 0에서 성립한다. 후자에서는 M의 공종성을 쓴다.

[VaultEmbed](VaultEmbed.lean) 는 더 일반적인 대각 전개를 다룬다. E = A ++ [(d+1,1,0)]이 표준이고 마지막 열의 제2성분의 부모가 맨 앞이면 빈 행렬 또는 000으로 시작하는 M에 대해 다음이 성립한다.

    A ++ liftBy(d+1, M)이 표준  <=>  M이 표준이고 M < E

이 사상은 E 미만에서 순서를 보존하고 M의 순위를 엄밀히 증가시키며 상을 E 미만에 유지한다. M의 끝이 000이 아닌 극한의 경우 모든 전개와 가환한다. 여기까지는 번역 사상에 관한 가정을 쓰지 않는다.

## 도중의 111부터 다시 읽기

A는 비어 있지 않고 뿌리가 하나인 임의의 접두사라 하고 B는 111과 211 묶음의 수열을 합친 부분이라 하자. A의 마지막 열이 B의 첫 첨자를 참조하면 A의 평가도 바뀐다. 이때도 [Side.initial_eq](VaultJointEq.lean) 에 의해 참조 대상 첨자 s를 고정하면 그보다 앞의 열들이 뿌리에 기여하는 값 b는 일정하다. F(x) = psi_0(b + psi_s(x))라 놓는다.

최초 불일치 후보에 대해 [Free.test](VaultFreeTest.lean), [Free.Cap.test](VaultFreeCut.lean), [Joint.test](VaultJointTest.lean) 는 A, B의 모양에 더해 각 묶음의 행렬이 원래 행렬보다 작은 표준 행렬인지, 필요한 항이 표준인지 등을 판정한다. 이 전제들이 성립하면 다음 행렬을 후보에서 제외할 수 있다.

- A B lift(M)에서 M이 비어 있지 않은 경우. 값은 F(evaluate(M))이다. [Free.bounds](VaultFreeSteps.lean) 와 [Joint.bounds](VaultJointSteps.lean) 는 M의 기본열에서 공종성을 도출한다. M은 여러 뿌리를 가질 수도 있다.
- D = A B 210인 경우. 값은 F(W_1)이다. A에서 B의 첫 열로의 참조가 없으면 [evaluate(D[i+1]) = evaluate(D)[i]](VaultFreeSeries.lean)이다. 참조가 있으면 [evaluate(D)[i] < evaluate(D[i+2]) < evaluate(D)[i+1]](VaultJointSeries.lean)이다.

[VaultChecks](VaultChecks.lean) 에서 A가 000 111 211 200인 경우와 000 111 211 210인 경우를 검사했다. 둘 다 첫머리의 연속 구간 밖에 있다. 검사는 위 일반 정리를 적용하기 위한 조건의 확인이며 이들을 포함한 전체 구간의 순위 보존은 미증명이다.

## 제2성분이 양수이고 제3성분이 0인 끝 열을 전개할 때

여기서는 표준 행렬 M의 첫 열 이외 모든 열의 제1성분이 양수라 하자. 열 번호는 0부터 센다. 끝 열 p의 제2성분의 부모를 r이라 하자.

### 복사 원본이 맨 앞인 경우

M = P (d+1,1,0)이며 r = 0이라 하자. F(x)는 P (d+1,0,0)의 끝의 o 값을 x로 고정하여 첫 열을 평가하는 [applyAt](VaultSocketRun.lean) 이다. [대입](VaultSocketTree.lean)은 비어 있지 않고 뿌리가 하나인 임의의 표준 행렬 B에 대해 P 뒤에 제1성분을 d+1만큼 올린 B를 붙인 행렬이 표준이면 그 평가값이 F(evaluate(B))임을 보인다.

    evaluate(M)      = F(W_1)
    evaluate(M[n+1]) = F^n(evaluate(P))

[전개 전](VaultSocketLimit.lean)과 [전개 후](VaultSocketOrbit.lean)의 식에는 순위 보존 가정이 없다. [Path.found](VaultSocketTest.lean) 가 참이면 추가로 모든 n에서 다음이 성립한다.

    evaluate(M)[n] <= evaluate(M[n+2]) < evaluate(M)

판정에서는 끝에서 뿌리 쪽으로 변하는 자식의 기여와 [정규화 조건](VaultSocketFrame.lean)을 조사한다. 이 조건들을 [첫 항부터 이후의 모든 반복에 쓸 수 있음](VaultSocketRead.lean)을 증명했다.

### 복사 원본이 임의의 열인 경우

[Case.orbit](VaultPivotRead.lean) 는 r이 0이든 양수든 쓸 수 있다. M의 마지막 o 값을 x로 고정했을 때 제i열의 값을 F_i(x)라 하자. s는 M[2]의 제r열의 o 값이다.

    o(M[n+2],r)      = F_r^n(s)
    evaluate(M[n+3]) = F_0(F_r^n(s))

[의존 관계의 순서](VaultPivotOrder.lean)에 의해 끝에 의존하지 않는 계산과 뒤따르는 복사본 안의 계산을 먼저 마칠 수 있다. [그 두 부분의 방정식](VaultPivotSplice.lean)에서 복사 횟수를 하나 늘렸을 때 제p열의 값이 원래의 제r열의 값과 일치함을 얻는다. 이 반복식에도 순위 보존이나 항의 표준성 가정이 없다.

[Trace.found](VaultPivotTest.lean) 가 참이면 대각화할 위치와 첫 항의 검사를 이용해 [모든 n에 대해](VaultPivotCover.lean) 다음이 따른다.

    evaluate(M)[n] <= evaluate(M[n+3]) < evaluate(M)

이 판정은 값의 변화가 자식에서 부모로 전해지고 도중의 첨자는 변하지 않는 경우를 다룬다. 판정이 거짓이어도 공종성이 깨진다고는 할 수 없다.

[정규화로 반복 위치가 하나 전진하는 경우](VaultPivotAdvance.lean)도 열마다 센다. [구체적인 예](VaultPivotExamples.lean)에는 복사 원본이 맨 앞이 아닌 경우도 포함된다.

## 끝이 (d,0,0)이고 d가 양수인 경우

끝 열의 행 0 부모를 r이라 하고 끝 위치를 r+L이라 하자. M[n]에서는 길이 L의 블록이 가로로 n번 놓인다. 아래에서는 n >= 2라 하자.

- [각 복사본의 뿌리 값](VaultFlatValues.lean)은 마지막 하나를 제외하면 공통된 항 u이다. 마지막만 원래 행렬의 끝을 제거하고 계산한 값 v가 된다.
- 원래의 r이 부모의 합에 들어갈 때 [둘째 복사본 이후](VaultFlatCount.lean)는 모두 합에 들어간다. 첫 복사본이 상승 대상이고 끝을 제거하면 topped가 되는 경우에만 처음 것을 세지 않는다. 세는 개수 k는 이 경우 n-1, 그 외에는 n이다.
- 이 식들은 표준 행렬에서 원래 평가가 [Good3](VaultFlat.lean) 를 만족할 때 사용할 수 있다. 아래 판정은 이 조건도 검사한다.

x = evaluate(M), y = evaluate(M[n])이라 하자.

| 판정이 참인 경우 | 결론 | 예시 |
|---|---|---|
| [Horizontal.found](VaultFlatTest.lean), v = u | y = x[k] | [000 111 210 320 400 등](VaultFlatExamples.lean) |
| [Horizontal.Short.found](VaultShortTest.lean), v가 u보다 작고 [smaller](VaultShort.lean) 가 참 | x[k-1] <= y < x[k] | [000 111 210 300 등](VaultShortExamples.lean) |
| [Horizontal.Delay.found](VaultDelay.lean), v = u이고 첫 기여가 정규화에 흡수되는 경우, k >= 2 | y = x[k-1] | [000 111 210 320 300 등](VaultDelayExamples.lean) |

모두 뿌리가 하나인 표준 행렬 M에 대한 충분조건이다. 첫 판정에서는 [정규화에서 인수를 나누는 위치](VaultFlatSplit.lean)를 기본열의 제1항에서 확인하고 임의의 양의 첨자로 옮긴다. 둘째 판정에서는 [복사본의 합](VaultShortSum.lean)에 대한 상계를 Buchholz의 관계 Lhd로 강화한다. 이로써 부모 인수를 대체한 뒤에도 표준항이 됨을 알 수 있으며 [뿌리까지 상계와 하계를 전달할 수 있다](VaultShortRead.lean).

## 셋째 행에서 한 열만 복사하는 경우

M의 마지막 두 열이 (d,e,0) (d+1,e+1,1)이면 [M[n+2]의 끝부분](VaultLadder.lean)은 (d+i,e+i,0)이 i = 0부터 n+1까지 나열된 것이다. 첫 위치를 r이라 하고 M[2]에서 r의 첨자를 V라 하자.

[Ladder.found](VaultLadderTest.lean) 는 V를 무한 부분 B와 유한 부분 k로 나누어 V = B+k임과 경로상의 정규화 등의 조건을 검사한다. 표준이고 뿌리가 하나인 M에 대해 판정이 참이면 모든 n에서 다음이 성립한다.

    o(M[n+2],r)      = psi_V(W_(V+n+1))
    evaluate(M[n+2]) = evaluate(M)[k+n+1]

[끝부분 계산](VaultLadderTerms.lean)에서는 1씩 증가하는 첨자 도중의 항이 정규화에서 사라진다. [첫 부분 계산](VaultLadderPrefix.lean)은 복사본 두 개로 제한할 수 있다. 둘을 [Case.exact](VaultLadderRead.lean) 로 연결한다.

[예시](VaultLadderExamples.lean) 중 000 111 210 321은 k = 0, 000 111 210 321 320 431은 k = 1이다.

[판정을 가정하지 않는 식](VaultLadderOrbit.lean)도 있다. s(v) = sf(v+1), C(v,0) = sf(W_v), C(v,n+1) = sf(psi_v(sumN([C(s(v),n)])))이라 하면 M[2]의 마지막 열 출력을 C(s(V),n)으로 놓고 첫 열을 다시 평가한 값이 evaluate(M[n+2])가 된다.

## 셋째 행에서 임의의 길이를 복사하는 경우

끝 위치를 p, 행 2의 부모를 r, L = p-r이라 하자. 첨자는 0부터 센다. D는 M[2]의 맨 앞 p+1개 열이다. F_i(x)는 D의 마지막 o 값을 x로 놓고 제i열을 다시 평가한 값이다.

- [Case.value](VaultThirdCut.lean) 에 의해 뿌리가 하나인 표준 행렬 M에 대해 n >= 2이면 evaluate(M[n]) = F_0(o(M[n],p))이다.
- [Case.common](VaultThirdFixed.lean) 에 의해 M[n]의 r과 p의 첨자 V, V'는 n >= 2에서 일정하다.
- M[n]의 평가가 Good3를 만족하면 [Case.copied](VaultThirdCopy.lean) 에 의해 x = o(M[n],p)에서 다음 값을 얻는다.

      o(M[n+1],p) = shO(V,V',F_r(x))

[Case.step_iff](VaultThirdOrbit.lean) 는 다음 Good3를 D에서 p보다 앞선 열의 검사로 귀착한다. r = 0이고 D의 끝 열이 첫 열의 직계 자식이면 [그 밖의 자식의 기여](VaultThirdDirect.lean)는 고정된다. [Root.loop](VaultThirdLoop.lean) 는 그 합과 새 자식의 기여로부터 Good3와 값의 식을 동시에 귀납법으로 보인다.

| 충분조건 | n >= 0에서의 결론 | [예시](VaultThirdExamples.lean) |
|---|---|---|
| [High.found](VaultThirdTest.lean) | x[n+1] < evaluate(M[n+2]) < x[n+2] | 000 111 210 300 111 |
| [Moving.found](VaultThirdExact.lean) | evaluate(M[n+2]) = x[n+2] | 000 111 210 210 111 |

여기서 x = evaluate(M)이다. 윗행의 x는 psi_0(b + W_w)이고 전개 후에는 [psi_0(b + psi_(n+1)(b))](VaultThirdHigh.lean) 이다. 아랫행에서는 [변화하는 W_w가 합이나 psi의 인수 안쪽](VaultThirdMoving.lean)에 있다.

### 복사 원본이 도중에 있을 때

r이 0이라는 제한을 없앴다. 아래의 판정은 표준이고 뿌리가 하나인 행렬에 대해 충분조건을 준다. 모두 M[2]에서 출발해 모든 n에 대해 M[n+2]의 Good3도 동시에 증명한다.

- [Rising](VaultRisingRoute.lean) 는 V' = V+1인 경우를 다룬다. V의 유한 부분을 l이라 하자. k = l+n+1이라 놓으면 x[k] <= evaluate(M[n+2]) < x[k+1]이다. 예를 들어 [000 111 210 321 321](VaultRisingExamples.lean) 에서는 첨자가 w+1, w+2, ...로 증가한다. [정규화에서 추출하는 합의 첫 부분이 구간 내에서 일정해지는 조건](VaultRisingSplit.lean)을 써서 부모에서도 상계와 하계를 유지한다.
- [Stride](VaultStrideTest.lean) 는 r과 끝 사이에 다른 부모가 들어가는 경우도 다룬다. 어떤 고정된 k에 대해 모든 n에서 evaluate(M[n+2]) = x[k+n+2]이다. 예를 들어 [000 111 211 111 211](VaultStrideExamples.lean) 에서는 k = 0, 000 111 211 111 210 321 421에서는 k = 1이다.

Stride의 발상은 마지막 첨자 s의 기본열이 일정한 항을 더하면서 진행하는 것을 이용하는 것이다. [Jump.next](VaultStride.lean) 는 s[k+1] = V'에서 출발하여 치환 shf(V,V',s[k+n+1])이 정확히 s[k+n+2]가 되는 조건을 준다. 이를 [주변의 합과 psi](VaultStrideMove.lean), [각 열의 평가](VaultStridePath.lean), [행렬 전체의 평가](VaultStrideRoute.lean) 순으로 들어 올린다.

### 끝의 복사본과 그 부모에서 첨자가 변하는 경우

- 행 0에서 마지막 복사본의 출력 X가 중간 복사본보다 작을 때를 [Layers](VaultLayersTest.lean) 에서 다룬다. i는 첫 복사본이 합에 들어가지 않으면 m-1, 들어가면 m이다. m >= 4이고 판정에 쓴 d에 대해 k = i-2+d라 두면 x[k] <= evaluate(M[m]) < x[k+1]이다. 판정에서는 d = 1과 d = 0을 시도한다. [첫 복사본이 정규화에서 사라지는 경우](VaultLayersFirst.lean)와 [마지막 복사본의 영향이 여러 부모에 이르는 경우](VaultLayersPass.lean)를 포함한다.
- 행 0에서 복사 원본이 첨자 계산에 쓰이는 잎이면 [Bumps](VaultBumpTest.lean) 의 조건 아래 m >= 2일 때 evaluate(M[m]) = x[m+1]이다. 예를 들어 [000 111 211 300 111 211 300](VaultBumpExamples.lean) 에서는 부모 첨자가 w^(m+1)이 된다. [복사본 하나당 기여](VaultBumpCopy.lean)는 부모의 지수에는 1, 부모의 합에는 0이다.
- 행 1에서는 [Raised](VaultPowerTest.lean) 를 [000 111 211 310 110 221 321 420](VaultLayersExamples.lean) 같은 예에 쓸 수 있다. 복사 시 변하는 값 X가 w^X = X를 만족함을 [모든 반복에 대해 보이고](VaultPower.lean) [도중의 열의 첨자에도 X를 대입한다](VaultPowerPlug.lean). [Orbit.series](VaultPowerOrbit.lean) 에서는 반복 번호를 n*(k+1)+i로 하는 일반형에서 공종성을 증명했다.
- 행 2의 Rising에서는 첫 복사본의 인수 c와 고정 부분 b에 대해 c <= b를 허용한다. [000 111 210 321 410 321](VaultLayersExamples.lean) 는 c < b의 예다.

## 세 가지 전개를 고정된 행렬로 읽기

[Recurrence.formula](VaultRecurrence.lean) 에서 M은 표준이고 뿌리가 하나이며 끝이 000과 100 어느 쪽도 아니라고 하자. n은 임의의 자연수이다. Good3이나 순위 보존을 가정하지 않는다.

    sequence(M,n) = evaluate(M[n+3])

sequence 계산에 쓰는 행렬은 M과 최대 3회 복사한 것으로 만든 행렬뿐이다. n에 따라 달라지는 것은 합에 넣는 횟수나 항의 반복 횟수이다.

- 행 0의 전개는 [Weighted.Case.formula](VaultWeightedFormula.lean) 이다. M[3]에서 가운데 복사본의 뿌리를 그 부모의 자식 목록에서 n+1회 읽는다. 첨자를 계산할 때 같은 목록을 참조하는 경우도 마찬가지이다. [자식의 대응](VaultWeightedKids.lean)과 [상승의 대응](VaultWeightedLink.lean)을 함께 [평가 방정식](VaultWeighted.lean)에 적용한다. 맨 앞의 복사본이 합에 들어가지 않는 점도 [고려했다](VaultWeightedRoot.lean).
- 행 1의 전개는 앞서 본 [Pivot.Case.orbit](VaultPivotRead.lean) 이다.
- 행 2의 전개에서는 첨자를 변수 v로 남겨 둔다. [Block.formula](VaultThirdUnconditional.lean) 에서는 다음 식을 쓴다.

      G(0,v)   = finishAt(v)
      G(i+1,v) = combine(v,G(i,next(v)))
      sequence(M,n) = F_0(G(n+1,V'))

  finishAt은 M[1]에서 r의 첨자를 v로 놓고 구한 r의 출력이다. next는 M[2]에서 r의 첨자를 v로 놓고 구한 p의 첨자이다. combine(v,y)는 M[2]에서 추가로 p의 출력을 y로 놓고 구한 r의 출력이다. [next는 y에 의존하지 않는다](VaultThirdBoundary.lean). [복사본을 하나 제거했을 때의 방정식](VaultThirdBlock.lean)과 [복사본 앞의 첨자가 일치한다는 사실](VaultThirdGlue.lean)을 쓴다.

## 전 영역에 대한 명제와 동치인 상한 조건

[Recurrence.complete_iff_layers](VaultLayersCases.lean) 에서 전 영역에 대한 명제는 다음 조건과 동치이다. M은 뿌리가 하나이고 길이가 2 이상이며 100을 포함하지 않고 outsideLayers가 참인 표준 행렬로 한정한다.

> evaluate(M)은 표준항이고 임의의 표준항 y에 대해 다음이 성립한다.
>
>     y < evaluate(M)  <=>  어떤 n에 대해 y < sequence(M,n)

최초의 불일치를 고려할 때 이보다 작은 모든 행렬에서의 정확성으로부터 sequence(M,n)의 각 항이 표준이고 수열이 엄밀히 증가한다는 것까지 따라온다. 남은 문제는 그 수열의 상한이 원래 평가값과 같은지 여부이다.


[Rise.complete_iff_outsideLayers](VaultLayersCases.lean) 에서는 [Complete](Forest.lean) 과 다음 명제의 동치를 보인다.

> outsideLayers M이 참인 임의의 M과 자연수 n에 대해 j >= n+2가 존재하여 evaluate(M)이 표준항이고 evaluate(M)[n] <= evaluate(M[j]) < evaluate(M)이 성립한다.

[판정](VaultCheck.lean)은 M, n, j가 주어지면 계산할 수 있다. 모든 n에 대한 j의 존재는 아직 증명하지 못했다.

최초의 불일치가 있다고 가정하면 [후보의 형태](VaultCases.lean)와 [접두사의 제약](VaultGuard.lean)이 따라온다. [rest](VaultTail.lean) 는 SRO[k]와 그 직후에 111이 있는 경우 그 열 및 211의 쌍을 건너뛴 나머지이다. 이 나머지가 R보다 크고 [2열 이상](VaultWide.lean)인 경우만 남는다. [back](VaultReturn.lean) 에 따라 나머지가 200으로 시작하는 경우 그 뒤에서 첫 번째 성분이 1로 돌아간다.

## 유한 열거와 최초의 불일치

[Sweep.list](VaultSweep.lean) 는 뿌리가 하나이고 100이 없는 길이 n 이하의 표준 행렬을 접두사부터 열거한다. [mem_iff](VaultSweepExact.lean) 에서 빠짐이 없음을 증명했다. [remain](VaultSweepCases.lean) 는 후보의 형태와 알려진 충분조건으로 추린 목록이다.

길이 8 이하에서 remain의 실행 결과는 다음 1건이었다.

    000 111 211 300 210 111 211 300

[Carrier](VaultCarrier.lean) 는 열 5의 첨자 변화가 상승을 통해 열 4에 전달되는 형태를 다룬다. 이 예에서 M[n]의 열 5와 열 4의 첨자는 모두 w^(n+1)이 된다. 첨자를 실제로 쓰는 열이 복사 원본의 부모와 달라도 된다. [refined](VaultSweepRefined.lean) 에서는 [이 경우](VaultCarrierTest.lean)도 제외한다. 길이 8까지라는 수치는 열거의 실행 결과이다.

[obstruction_iff](VaultObstruction.lean) 는 전 영역에서의 명제가 실패하는 것과 다음 중 하나가 일어나는 후보가 존재하는 것이 동치임을 보인다. 후보보다 작은 표준 행렬은 모두 정확하며 sequence(M,n)의 각 항은 표준이고 수열은 엄밀히 증가한다.

1. evaluate(M)이 표준항이 아니다.
2. 어떤 n에 대해 evaluate(M) <= sequence(M,n)이다.
3. 어떤 표준항 y < evaluate(M)에 대해 모든 n에서 sequence(M,n) < y이다.

## 행 0과 행 1의 비교 조건 해소

p는 끝 열 번호, r은 복사 원본, o(i)는 열 i의 출력, v(i)는 그 첨자이다. Good3은 모든 열의 o와 v가 표준항이고 각 부모가 합에 포함하는 자식의 출력이 왼쪽부터 단조 비증가한다는 뜻이다.

[Truncation.erase](VaultTruncateApply.lean) 는 표준 행렬 M에서 마지막 1열을 삭제한 행렬 T를 다룬다. M이 Good3이고 T의 모든 열의 o가 표준항이면 T도 Good3이고 남은 각 열 i에 대해

    o_T(i) <= o_M(i)    v_T(i) <= v_M(i)

가 성립한다. [첨자 계산](VaultTruncateSub.lean)과 [출력 계산](VaultTruncate.lean)을 호출 순서에 따라 동시 귀납법으로 증명했다. T에서 세는 자식은 M에서 세는 자식의 맨 앞부분이며 T에서 마지막으로 세는 자식 앞까지의 출력은 일치한다. 마지막 자식의 첨자가 바뀌면 그 자식의 T에서의 인수는 0이 된다.

x = evaluate(M)으로 놓자. [두 행의 sandwich](VaultLowerRows.lean)는 뿌리가 하나인 표준 행렬 M이 Good3이고 T의 모든 출력이 표준항이면 다음을 준다.

- 행 0에서는 r > 0이고 M[k+3]이 Good3이면 x[k+1] <= evaluate(M[k+3]) <= x이다. 중간 복사본과 마지막 복사본을 비교해 [부모의 출력](VaultLocalCounted.lean)의 상계를 얻는다. 첨자에 영향을 주는 경우는 [부모](VaultLocalParent.lean)와 [조부모](VaultLocalGrand.lean)로 나누어 [끝을 삭제했을 때의 합](VaultLocalDrop.lean)으로 귀착시킨다.
- 행 1에서는 0 <= m <= k인 모든 m에 대해 M[m+3]의 모든 열의 출력이 표준항이면 x[k] <= evaluate(M[k+3]) <= x이다. [첫 비교](VaultTruncateApply.lean)에서부터 [상계](VaultLocalCap.lean)를 유지한다. [복사 원본에서의 대각 반복](VaultLocalDiagonal.lean)이 하계를 준다.

맨 오른쪽의 등호를 허용한다. 최초의 불일치에서는 전개한 값이 엄밀히 증가하므로 더 뒤에 있는 전개의 상계를 써서 엄밀한 부등식으로 만들 수 있다. [obstruction_misses](VaultLocalTest.lean) 가 이 논증이다.

## 전 영역에 충분한 두 명제

[complete_of_good](VaultIsolate.lean) 에서는 다음 두 명제로부터 전 영역에서의 순위 보존과 역변환이 따라온다.

1. 모든 표준 행렬이 Good3을 만족한다.
2. refined에 남는 행 2의 후보 M에 대해 임의로 큰 n에서 어떤 s >= 0이 존재하여 다음을 만족한다.

       X = o_M(r)
       fsD(X,natT(n+1)) <= o_{M[s+n+3]}(r) <= X

fsD는 대각화에 쓸 항을 지정하는 기본열 연산이다. [복사 원본의 인수가 극한이라는 사실](VaultUpperRow.lean)과 [r 왼쪽에서 평가에 관여하는 열](VaultLocalCut.lean)을 이용해 [이 상계와 하계를 뿌리까지 전달한다](VaultLocalPropagate.lean). [complete_of_regular](VaultIsolate.lean) 에서는 가정 1을 후보와 그 전개 결과 등으로 한정할 수 있다. 둘은 충분조건이며 둘 다 전 영역에서는 아직 증명하지 못했다.

## 행 2에서 끝 열의 부모에 따라 나누기

이하에서는 후보 M과 모든 M[n+1]이 Good3을 만족한다고 가정한다. p = r+L이 끝이며 행 2의 부모가 r, 행 0의 부모가 q이다. V = v_M(r), X = o_M(r)로 놓는다.

- q = r이고 끝 열로의 상승이 없다. [CountedRoot.bounds](VaultCountedBounds.lean) 는 모든 k에서 fsD(X,natT(k)) < o_{M[k+2]}(r) < X를 보인다. [마지막 자식을 삭제하는 부등식](VaultBeforeLast.lean)과 [초깃값 평가](VaultCountedSeed.lean)를 거친 뒤 [반복식](VaultCountedForm.lean)에 [상계](VaultFixedLimit.lean)를 적용한다.
- q = r이고 p-1에서 p로 상승한다. [Upgrade.orbit와 bound](VaultUpgradeBounds.lean)에 의해 M[1]의 r의 인수에 sh(V,V+1)을 m번 적용하면 M[m+1]의 인수가 된다. k <= m+1이면 fsD(X,natT(k)) <= o_{M[m+1]}(r) <= X가 성립한다.
- q != r이면 행 0에서 q의 부모는 r이고 p는 q의 bump이다. q를 r의 합에 포함하고 q 앞까지의 인수 B가 sh(V,S)에서 불변이면 [Middle.bounds](VaultMiddleBounds.lean) 가 첫 경우와 같은 엄밀한 상계와 하계를 준다. S는 M[2]의 q의 첨자이다.

[Thin.Basic과 Thin.Context](VaultThin.lean)는 행렬 구조, 평가의 정합성, Good3, 평가 순서와 1열 삭제 부등식만을 쓴다. [replay](VaultReplayProof.lean) 는 Ytosk의 기존 증명항과 명제의 상수를 치환해 매번 커널에서 새 정리로 검사한다. 원래의 강한 가정 중 이 형태로 쓸 수 없는 부분에는 [별도의 증명](VaultThinMiddle.lean)을 준비했다.

[complete_of_gaps](VaultNarrowRoot.lean) 에서는 행 2의 비교 조건을 [Gate.Missing](VaultGate.lean) 로 한정했다. 남은 것은 q != r이고 다음 둘 중 하나인 경우이다.

1. q-1에서 q로 상승하며 r의 합에 q를 포함하지 않는다.
2. q를 포함하지만 B가 불변이 아니며 UpgSibV도 성립하지 않고 q보다 앞에서 세지 않는 자식 d 중 v_M(d) <= S인 것이 있다.

이는 반례가 있다면 만족해야 하는 조건이다. 이 조건을 만족하는 행렬이 실제로 반례가 된다고 할 수는 없다.

## q != r에서의 공통 점화식

q를 세는지와 무관하게 M과 M[n] (n >= 2)이 Good3을 만족한다고 하자. G는 끝 열 p를 제외한 q의 bump의 기여를 1에 더한 합이며 S = V + w^G로 놓는다. X_n은 M[n]에서 r의 출력의 인수로 놓는다.

    o_{M[n]}(r) = psi_V(X_n)
    X_(n+1) = sh(V,S,X_n)
    o_{M[k+2]}(r) = psi_V(sh(V,S)^k(X_2))

[전개 후의 부모와 자식](VaultIndirectLayout.lean)을 살펴보면 M[n]에서 r이 마지막으로 세는 자식은 q이고 q가 세는 자식은 p뿐이다. [첨자 계산](VaultIndirectLevels.lean)에서 r의 첨자는 V이고 q와 p의 첨자는 모두 S이다. r이 q보다 앞에서 세는 자식의 출력은 n에 의존하지 않는다.

그 자식들만으로 만든 인수를 B로 놓는다. [X_n은 B보다 크고 모든 덧셈항은 psi_S(0) 이상이다](VaultIndirectFrame.lean). 따라서 sh(V,S,X_n)의 덧셈항은 모두 psi_(S+1)(0) 이상이 된다. 이에 따라 q와 r 양쪽에서 정규화한 결과가 sh(V,S,X_n) 자체가 된다. [Indirect.orbit](VaultIndirectOrbit.lean) 가 이 점화식을 임의의 k에 적용한 정리이다.

### 유한 개의 항으로 모든 k 비교하기

[Indirect.test](VaultIndirectTest.lean) 는 o_M(r)의 인수와 X_2를 짝지어 [오른쪽 끝을 따라간다](VaultIndirectRoute.lean).

- 합이면 첫 덧셈항이 일치하고 sh(V,S)에서 불변임을 확인한 뒤 나머지를 비교한다.
- psi_a의 인수에 들어갈 때는 첨자 a가 일치하고 V < a이며 shf(V,S,a) = a임을 확인한다.
- 원래 항이 psi_U(0)이고 U = V + w^(G+1)이면 상대 항의 첫 첨자 t가 표준항이고 V < t < U이면 된다.
- 원래 항이 psi_A(0)이고 상대 항의 첫 첨자 D가 표준항이며 V < lev(D)이면 A와 D 내부를 같은 규칙으로 비교할 수 있다. 이 범위에서는 shf와 sh가 일치하며 반복해도 범위를 벗어나지 않는다. [예](VaultIndirectExamples.lean)의 000 111 211 310 111 211에서는 이 규칙으로 첨자를 한 단계 내려간다.

이 판정을 통과하면 [Route.bounds](VaultIndirectSandwich.lean) 에서 모든 k에 대해

    fsD(o_M(r),natT(k)) < o_{M[k+2]}(r) < o_M(r)

가 따라온다. [complete_of_finite_tests](VaultRouteGap.lean) 는 모든 표준 행렬에서의 Good3과 남은 행렬에서의 이 판정 성공을 전 영역에 대한 충분조건으로 삼는다. 각 행렬에 대한 판정은 유한하지만 행렬 길이에 상한은 없다. 판정의 실패만으로 반례가 되지는 않는다.

## Good3의 귀납법에서 살펴볼 위치

[Sound](VaultExtensionSound.lean) 는 Good3과 FrameOT의 쌍이다. FrameOT는 자식을 왼쪽부터 합에 넣는 도중의 각 단계에서도 부모의 항이 표준형이라는 조건이다. 이는 Good3을 강화한 가정이다.

M의 끝 열 번호를 p, T = M.take p로 놓는다. T가 Sound이고 M에서 처음 문제가 발생하는 부모를 i로 놓는다. ‘처음’은 [평가에 쓰이는 호출 순서](VaultExtensionSound.lean)로 측정한다. i의 첨자와 i가 세는 자식의 값은 이미 표준항이다.

- [Data.agree](VaultExtension.lean) 에 의해 끝 열 추가의 영향을 받지 않는 계산은 T와 M에서 같다. 여기서 M의 Good3은 필요 없다.
- [새 끝 열 p](VaultReadyLeaf.lean) 자체를 세는 경우 p가 부모의 표준형을 깨뜨리는 일은 없으며 [그 앞의 어느 형제의 출력도 넘지 않는다](VaultReadySibling.lean).
- i가 세는 자식 j 중 검사가 필요할 수 있는 것은 [Candidate](VaultExtensionEdges.lean) 의 두 종류로 한정된다. 둘 다 j < p이다.
  1. T에서는 세지 않다가 M에서 새로 세는 j이다. 이는 p의 행 0의 부모이며 i가 마지막으로 세는 자식이다.
  2. T에서도 세지만 값이 바뀐 j이다. M에서 j보다 뒤에서 세는 자식은 최대 1개이다.

[Probe](VaultReady.lean) 는 다음 두 가지를 조사한다.

1. j의 바로 왼쪽에서 세는 자식 a가 있으면 o_M(j) <= o_M(a)이다. 기존 자식은 [값이 커졌을 때](VaultExtensionPair.lean)만 확인하면 된다.
2. v_M(i) < v_M(j)일 때의 [성분의 상계](VaultExtensionSafe.lean)이다. j의 출력을 psi_s(y), j를 포함한 직후 부모의 인수를 D로 놓는다. 부모의 첨자 단계에서 본 y의 모든 성분이 D 이하이고 D != y일 때는 s의 모든 성분도 D 이하라는 뜻이다.

[all_sound](VaultReadyScan.lean) 는 모든 표준 행렬에서의 Sound와 이 귀납법의 국소 조건 Scan이 동치임을 보인다. [complete_of_scan](VaultReadyScan.lean) 는 Scan과 RootGap에 남은 행렬에 대한 Indirect.test의 성공을 가정해 전 영역에 대한 결론을 준다. 두 가정 모두 전 영역에서의 증명이 남아 있다.

## 끝 열을 추가할 때의 성분 추적

[Review](VaultWalkReview.lean) 에서는 부모 i보다 먼저 계산한 부모에 대해서는 자식의 출력 순서도 귀납 가정에 넣는다. 또한 정규화로 첨자 s가 사라지는 D = y의 경우에도 s의 성분이 D 이하일 것을 요구한다. 이를 추가한 성질을 [Valid](VaultWalkBound.lean) 로 삼았다. review_iff가 보이는 동치는 모든 표준 행렬에서의 Valid와 Review 사이의 동치이다.

### 새로 합에 들어가는 열

열 j의 첨자가 j-1에서의 상승 대상이라고 하자. j를 셀 때 그 직전에 세는 형제를 d로 놓는다.

1. [previous](VaultWalkPath.lean) 는 d의 존재와 o(d)의 계산에서 v(j)의 계산까지 마지막 기여를 따라가는 경로의 존재를 보인다. 바로 앞의 형제를 세지 않을 때는 그 형제의 첨자를 쓰는 한 단계 앞의 부분 트리로 돌아간다. 도중에 건너뛰는 형제 수에는 상한이 없다.
2. [guard](VaultWalkGuard.lean) 는 행 1의 조상 관계를, [through_bump](VaultWalkBump.lean) 는 첨자에 쓰는 마지막 손자의 성분을 보존한다. [carry](VaultWalkCarry.lean) 에 의해 부모 i에서 보이는 v(j)의 성분은 d의 출력의 인수에 들어 있거나 인수가 0이면서 첨자에 들어 있다.
3. [stored](VaultWalkStored.lean) 는 그 성분들이 모두 j를 포함하기 전 부모의 인수 B에 포함됨을 보인다. 여기서 필요한 순서 조건은 왼쪽 자식들과 계산이 끝난 부모에 대한 것뿐이다.

T에서는 세지 않고 M에서 처음 세는 j < p는 [이 상승의 대상이며 j가 세는 자식은 없거나 p뿐이다](VaultWalkFresh.lean). [j의 인수의 성분은 0으로 한정된다](VaultWalkZero.lean). 따라서 B 시점에서 부모가 표준형이면 [fresh_bound](VaultWalkRisk.lean) 에 의해 j의 두 성분 조건이 성립한다. **형제와의 순서 비교는 별도로 필요하다**.

### 이전부터 세던 열

[grow](VaultWalkGrowth.lean) 는 i의 출력보다 먼저 호출한 첨자와 출력이 끝 열 추가로 작아지지 않음을 보인다. M 전체의 Good3은 쓰지 않는다. [첨자 비교](VaultWalkSub.lean)와 [마지막으로 세는 자식의 비교](VaultWalkMove.lean)에 대한 동시 귀납법이다.

[Risk](VaultWalkRisk.lean) 와 [split_risk](VaultWalkSplit.lean) 에서 성분의 부등식이 처음 깨진다면 T에서 세던 j의 출력이 엄밀히 증가하고 다음 중 하나가 일어남을 알 수 있다. a = v_M(i), s = v_M(j), o_M(j) = psi_s(y)로 놓고 D는 j를 넣은 직후의 인수이며 a < s라고 하자.

- **첨자가 증가한다**. T에서 j는 topped이다. 즉 자식이 없거나 마지막 자식이 bump이다. s가 증가하고 j-1에서 j로의 상승은 없으며 j의 행 2가 0이 아니거나 j 자체가 다른 열로 상승한다. D를 넘는 성분은 s에 있다. [이때의 인수](VaultWalkTop.lean)의 성분은 1 이하이거나 s의 성분이다.
- **첨자가 불변이다**. T에서 j는 topped가 아니다. D를 넘는 성분은 y 안에서 단계 a에서는 보이지만 단계 s에서는 보이지 않는다. s의 성분도 T에서의 j의 인수의 성분도 아니다. [advance](VaultWalkBound.lean) 의 비교에 의해 기존 성분은 상계를 유지한다.

[holds](VaultWalkList.lean) 와 [complete_of_review](VaultWalkReview.lean) 를 합치면 전 영역에 대해 남은 충분조건은 형제 비교 Pairs, 위 두 실패를 배제하는 Clear, 행 2의 RootGap에 대한 Indirect.test의 성공이다. 각각 전 영역에서의 증명이 남아 있다.

### 모든 표준 행렬에서의 필요충분조건

[good_iff](VaultWalkRecover.lean) 에서 모든 표준 행렬에 대한 Good3과 Review의 동치를 증명했다.

- [retained](VaultWalkRetained.lean) 에 의해 바뀐 첨자의 성분이 상계를 깬다고 가정하면 정규화에서 그 첨자는 사라지지 않는다. [regular](VaultWalkRegular.lean) 에서 전 영역에서의 Sound와 Review가 동치가 된다.
- [recover](VaultWalkRecover.lean) 에서는 j를 넣기 직전 부모의 표준성을 복원한다. j를 이전부터 세었다면 T에서 같은 합을 쓴다. 새로 센다면 j는 마지막 자식이다. 직전의 합 B가 비어 있지 않으면 y < o(j) <= B가 성립하고 다시 쓰기가 일어나지 않으며 B가 최종 인수의 맨 앞부분이 된다. 전 영역에서의 Good3을 가정하고 길이에 대한 귀납법으로 전 영역에서의 Sound를 얻는다.

### 형제의 첨자와 출력

[Twins](VaultWalkAnchor.lean) 는 행 0의 부모가 같은 연속한 두 자식의 열이 같고 행 1이 부모보다 크며 행 2가 1이면 오른쪽의 첨자가 왼쪽 이하가 된다는 조건이다. 합에 포함하지 않는 자식도 함께 비교한다. 모든 표준 행렬에서의 Twins를 Matching이라 부른다. **Matching 자체는 아직 증명하지 못했다**.

- [different](VaultWalkColumns.lean) 는 세는 자식의 열이 다를 때 오른쪽 자식 j가 j+1을 참조하는 경우를 제외하면 오른쪽 첨자가 왼쪽 첨자보다 작음을 보인다. 여기에는 Twins가 필요 없다.
- [next_le](VaultWalkForward.lean) 는 j+1의 바로 앞 형제를 이용해 Twins로부터 j+1로의 참조도 다룬다. [subs](VaultWalkTwins.lean) 는 세는 자식의 첨자가 비증가함을 도출한다. 새로 세는 자식에서는 [fresh_pair](VaultWalkTie.lean) 에 의해 첨자가 같아도 출력 순서가 유지된다.
- 따라서 [Ties](VaultWalkPairs.lean) 가 조사하는 것은 이전부터 세던 오른쪽 자식의 출력이 증가하고 열과 첨자가 모두 같으며 오른쪽 자식이 비어 있지 않은 합을 가지는 경우의 인수 비교뿐이다.
- [complete_of_twins](VaultWalkReduce.lean) 는 Matching, 국소적인 Ties와 Clear, HiddenTest로부터 전 영역에 대한 결론을 준다. Good3 아래에서 Twins로부터 UpgSibV를 얻으므로 행 2의 RootGap 중 q를 세는 경우는 사라진다. HiddenTest는 q를 세지 않는 경우 Indirect.test가 성공한다는 뜻이다.

### 첨자 쪽에서 상계가 깨질 때의 귀결

이하에서는 Twins를 가정한다. 부모 i가 j를 세며 a = v(i) < s = v(j)라고 하자.

1. [narrow](VaultWalkNarrow.lean) 는 행 1이 부모보다 크고 행 2가 1인 열의 첨자에 대해 첫 단계가 부모의 첨자 이하이거나 이를 넘는 경우 W_t 꼴로서 부모보다 높은 단계에서 보이는 성분이 0뿐임을 보인다. [낮은 손자](VaultWalkLow.lean)의 첨자는 부모의 첨자 이하이고 [높은 손자](VaultWalkHigh.lean)는 마지막 잎이 된다. 높은 항이 있으면 [그 앞의 낮은 항을 흡수한다](VaultWalkLevel.lean).
2. [right와 risk_row](VaultWalkRight.lean)에서 j+1로 상승하는 경우 a에서 보이는 s의 성분은 0으로 한정되고 InIndex의 경우 j의 행 1은 i보다 크며 행 2는 1이 된다.
3. [excess_omega](VaultWalkExcess.lean) 는 D의 모든 덧셈항이 거듭제곱의 인수보다 클 때 거듭제곱에 D 이상의 성분이 있으면 인수에도 D 이상의 성분이 있음을 보인다. [from_grand](VaultWalkGrand.lean) 에서 bump인 자식의 출력까지 되돌린다. 높은 잎이라면 [relay](VaultWalkRelay.lean) 에서 오른쪽 형제의 첨자로 옮겨 계산 순위를 낮춘다.
4. [index_return](VaultWalkStrict.lean) 에 의해 InIndex에서 상계가 깨진다면 j 또는 그 오른쪽 형제 q, 그 bump인 자식 d, d의 자식 k가 존재하며 v(k) = a이고 psi_a(D) < o(k)이다. 등호가 성립하면 k의 출력의 표준성과 모순된다.

### 인수 쪽도 같은 비교로 귀착된다

[Hidden](VaultWalkHidden.lean) 는 단계 a에서는 보이지만 단계 s에서는 보이지 않는 큰 성분의 출처를 기술한다. 첨자가 a 이상 s 미만이고 인수가 D 이상인 psi가 단계 a에서 보이는 곳에 있다는 조건이다. D의 각 덧셈항이 W_s 이상이라는 사실을 이용하여 [합과 정규화](VaultWalkPieces.lean), [거듭제곱](VaultWalkPower.lean), [평가 호출](VaultWalkSources.lean)을 거슬러 올라간다.

j부터 아래로 행 1이 i보다 큰 동안만 진행한다. j의 bump 아래는 별도로 다룬다. 이 범위에서 [자식을 갖는 열의 첨자는 s 이상](VaultWalkFloor.lean)이 된다. 따라서 그 열 자체가 위의 psi를 만드는 일은 없다. 오른쪽 형제의 첨자로 옮기는 경우 첨자 쪽의 결과를 이용한다. [처음으로 행 1이 i 이하가 되는 열](VaultWalkExit.lean)의 첨자는 a 이하이다. 거기서 큰 성분이 보이려면 첨자가 a와 같아야 한다.

[trace](VaultWalkTrace.lean) 와 [both](VaultWalkBoth.lean) 에서 어느 쪽 실패로부터도 다음과 같은 열 k의 존재가 따라온다.

- j 아래에서 행 1이 i 이하로 처음 돌아오는 열이거나 j보다 오른쪽에 있는 형제의 bump 바로 아래에서 돌아오는 열이다. 정확한 위치는 [Reentry](VaultWalkBack.lean) 로 지정한다.
- i의 출력보다 먼저 계산되며 v(k) = a이고 o(k) > psi_a(D)이다.

[complete_of_returns](VaultWalkCriterion.lean) 에서는 전 영역에 대한 충분조건을 Matching, Comparisons, HiddenTest로 정리했다. Comparisons는 Ties와 위 위치의 k에 대해 o(k) <= psi_a(D)를 요구하는 ReturnBound의 두 조건이다. 상계를 깨는 성분이 있다는 가정은 ReturnBound에 포함하지 않았다. 이 조건의 필요성은 보이지 않았다.

### 전개 후의 열을 반복하여 계산하지 않고 비교하기

이하에서는 행 2에서 q가 r에 의해 세어지지 않는 경우로 한정한다. p는 마지막 열의 위치이고 q는 p의 행 0의 부모이며 r은 p의 행 2의 부모로 q와 다르다. 첨자는 0부터 센다.

    P = M[2]의 맨 앞 |M|개 열
    V = v_M(r)
    G = 1과 q의 자식 중 p보다 앞에 있는 자식의 bumpTerm의 합
    S = V + w^G
    X = M에서 r의 출력 psi_V(X)의 인수
    B = P에서 r이 q보다 앞의 자식을 다 센 시점의 인수
    Y = M[2]에서 r의 출력 psi_V(Y)의 인수

[원래 q의 첨자](VaultSeedTarget.lean)는 V + w^(G+1)이고 [P에서 q의 첨자](VaultSeedLower.lean)는 S가 된다.
[Seed](VaultSeedSound.lean) 는 X와 B 사이의 Route이다. 원래 행렬과 같은 길이의 행렬만으로 기술할 수 있다.

- [prefix_le](VaultSeedPrefix.lean) 에서 M[1]의 인수가 B 이하임을 보였다. B가 0이 아니면 [pair](VaultSeedPair.lean) 에 의해 Y는 B를 이동한 값 이하이거나 B에 끝 부분을 추가한 형태이다. 전자에서는 B를 k번과 k+1번 이동한 값 사이에 Y를 k번 이동한 값이 놓인다. 후자에서는 끝 부분의 추가가 Route를 보존한다. [seed_bounds](VaultSeedSound.lean) 에 의해 모든 표준 행렬에서의 Good3과 Seed로부터 모든 k에서 엄밀한 상계와 하계가 따라온다.
- [fixes](VaultSeedFixed.lean) 는 Good3과 Twins 아래에서 q를 향한 참조가 있어도 X가 이동으로 변하지 않음을 보인다.
- [Fork.same](VaultSeedFork.lean) 에 따르면 M과 P에서 같은 부모가 q보다 앞에서 같은 자식을 셀 때 부모의 첨자와 그 자식 앞까지의 출력열이 일치한다.

### 어느 자식까지 살펴보아야 하는가

이하에서는 Matching과 모든 표준 행렬에서의 Good3을 가정한다. r이 마지막으로 세는 자식을 d로 놓는다. [front](VaultSeedFront.lean) 에서 d의 존재와 d의 출력에서 q의 첨자로 나아가는 경로를 얻었다.

- d가 자식을 세지 않을 때 [follow](VaultSeedFollow.lean) 와 [Front.linked](VaultSeedFront.lean) 에 의해 d부터 q까지는 형제를 향한 참조의 열이 된다. 중간 형제들을 셀 필요는 없다. 각 단계는 bump 아래의 높은 잎에서 다음 형제 j로 나아간다. 여기서 [Link.value](VaultSeedTower.lean) 에 의해 v(d) = W_(v(j))가 된다. P 쪽에서도 같은 형태를 읽어 [linked](VaultSeedLinked.lean) 가 단계 수에 상한을 두지 않고 Seed를 도출한다.
- d가 자식을 셀 때는 [Flat](VaultSeedFlat.lean) 의 e를 마지막으로 센다. e의 행 1의 부모는 r이고 행 2는 0이다. e가 자식을 세지 않는다면 [Flat.jump](VaultSeedJump.lean) 에서 e+1의 형제로 옮기고 그곳부터 q까지는 위와 같은 경로가 된다. [normalize](VaultSeedLow.lean) 에서 마지막 항의 첨자가 부모의 첨자 이하일 때의 정규화를 비교하고 [terminal](VaultSeedTwo.lean) 에서 Seed를 얻었다.

[complete_of_deep](VaultSeedCriterion.lean) 는 Matching, Comparisons와 남은 경우의 Seed로부터 전 영역에 대한 결론을 준다. 남은 경우는 r, d, e가 모두 자식을 세는 경우이다. 예를 들어 000 111 211 210 310 111 211에서는 r = 0, d = 1, e = 3, q = 5가 된다.

### 세는 자식을 끝까지 따라가기

[constant](VaultSeedLaneRoot.lean) 는 마지막으로 세는 자식을 몇 단계 따라가도 행 1의 값이 d와 같은 경우를 다룬다. 또한 [Route.no_fixed](VaultSeedNoFixed.lean) 에서 비교하는 값 사이에 이동의 고정점이 들어가지 않음을 이용해 [Tail.up](VaultSeedNormalize.lean) 와 [Context.resolve](VaultSeedLast.lean) 에서 행 1의 값이 도중에 바뀌는 경우도 다루었다. 예를 들어 000 111 211 210 321 420 410 111 211에서는 r = 0, d = 1, q = 7이고 경로 0, 1, 3, 4, 6의 행 1은 0, 1, 1, 2, 1이 된다. 끝점 6의 높이가 d와 같으므로 이 경우의 Seed가 따라온다.

[complete_of_tips](VaultSeedHigh.lean) 의 충분조건은 Matching, Comparisons, HighTips이다. HighTips가 묻는 것은 자식을 세지 않고 행 1이 d보다 높은 끝점 j에 대해 M과 P에서 j의 첨자를 각각 a와 b로 놓을 때 psi_a(0)과 psi_b(0) 사이에 Route가 있는가이다.

### 끝점의 높이에 관한 가정 제거하기

[complete_of_order와 complete_of_comparisons](VaultSeedReduction.lean)에서는 HighTips를 가정하지 않는다. 전자는 Matching과 모든 표준 행렬에서의 Good3으로부터, 후자는 Matching과 Comparisons로부터 Complete를 도출한다. 기본열 전개에 대한 추가 부등식은 필요 없어졌다. 이들은 아직 조건부 정리이다.

[Context.solve](VaultSeedSolve.lean) 는 열의 출력을 계산하는 호출 순위에 대해 귀납한다. 행 1의 값이 높고 세는 자식이 없는 열에서도 [highEnd](VaultSeedEndJump.lean) 와 [highBump](VaultSeedEndBump.lean) 를 통해 순위가 엄밀히 작은 출력 호출로 돌아갈 수 있다.

- [calc_bump](VaultSeedBumpValue.lean) 에서 마지막 손자의 출력 x를 꺼내면 첨자가 s + w^(B + w^(C + x))가 된다. s는 행 1의 부모의 첨자이고 B와 C는 각각 바깥과 안쪽에서 먼저 더한 합이다.
- [parentFixed](VaultSeedBehind.lean) 와 [sameBumps](VaultSeedEarlier.lean) 등에 의해 s, B, C는 양쪽에서 일치하며 이동으로 변하지 않는다. [Route.cut](VaultSeedCut.lean) 에 의해 양쪽 합에서 왼쪽 항을 같은 위치까지 남긴다. [PairOT.powerSum](VaultSeedPowerSum.lean) 에서 거듭제곱 후에도 다음 합의 비교에 필요한 성질이 남는다.
- [bumpIndex](VaultSeedBumpIndex.lean) 에서 거듭제곱을 두 번 거쳐 원래 첨자로 돌아가며 [from_matching](VaultSeedAll.lean) 에서 길이 제한이 없는 Seed를 얻는다.

### 형제 비교를 전 영역의 가정에서 제거하기

[matching](VaultOrderMatching.lean) 에 의해 모든 표준 행렬에서 Good3이 성립하면 Matching이 따라온다. [earlier](VaultOrderEarlier.lean) 는 전개 전부터 있는 형제, [step](VaultOrderStep.lean) 는 복사본의 경계를 포함한 임의의 형제를 다룬다. 간접적인 경우의 [from_matching](VaultSeedAll.lean) 는 원래 행렬로 한정한 Twins로 충분하다. 따라서 전개에 의한 생성에 대한 귀납법으로 이 가정을 제공할 수 있다. [complete_of_regular](VaultOrderMatching.lean) 의 가정은 Good3의 전 영역 성립 하나이다.

### Good3을 출력의 표준성과 행 2의 뿌리로 나누기

[regular_iff](VaultRegularEquiv.lean) 에서 모든 표준 행렬에서의 Good3과 다음 두 조건의 논리곱이 동치가 되었다.

- 각 열의 출력이 표준항이다. 첨자의 표준성은 여기서 도출할 수 있다.
- [Centres](VaultRegularCentre.lean) 가 성립한다. 행 2에서 전개하는 Good3인 행렬 M에서 끝 열의 행 2의 부모를 r로 놓는다. n이 2 이상이면 M[n]의 r에서 세는 자식의 출력이 비증가 순서이고 r의 출력은 M에서의 r의 출력 이하가 된다.

행 0은 [flat](VaultRegularFlat.lean) 와 [earlierStep](VaultRegularShort.lean) , 행 1은 [pivot](VaultRegularPivot.lean) 에 의해 출력의 표준성과 전개 원본의 Good3으로 충분하다. 행 2의 기존 각 열에서는 [old](VaultRegularOld.lean) 가 출력과 첨자의 호출 순위를 이용해 자식의 내림차순과 값의 상계를 동시에 보인다. 새로운 각 열은 [copy2](VaultRegularCopy.lean) 와 [copied](VaultThirdCopy.lean) 로 다룰 수 있다. 이들을 종합한 [complete](VaultRegularEquiv.lean) 는 아직 조건부이다.
