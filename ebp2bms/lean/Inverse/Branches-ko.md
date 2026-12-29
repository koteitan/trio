[← Back](../README.md) | [Chinese (Simplified)](Branches-zh-Hans.md) | [Chinese (Traditional)](Branches-zh-Hant.md) | [English](Branches.md) | [Japanese](Branches-ja.md) | [Korean](Branches-ko.md)

# (110)과 (211) 아래에 행렬 넣기

[순위의 정의](Rank-ko.md) | [거듭제곱과 로그](Epsilon-ko.md) | [Lean 계산 예시](BranchExamples.lean)

## 역함수와 순위 보존을 조건 없이 증명한 구간

[LowCut.lean](LowCut.lean) 의 `Low.segment.run?` 는 다음 두 구간을 상호 변환한다.

| 체계 | 범위 |
|---|---|
| 확장 부흐홀츠 | 0 이상 psi_0(W_w + psi_1(W_1)) 이하인 가산 표준항 |
| 3행 BMS | 빈 행렬에서 (000)(111)(110)(210)까지의 표준 행렬 |

w는 최소 무한 서수이고 W_a는 psi_a(0)이다. 행렬의 순서는 왼쪽부터의 사전식 순서다.
평가에는 ytosk의 `Val`, 순위에는 googology-lean의 `Rewrite.rank (bmsAllL_wf 2)` 를 사용했다.

- `Low.run_iff` 에 의해 역함수가 M을 반환하는 것과 M이 구간에 속하며 원래 항으로 평가되는 것이 동치다.
- `Low.rank_val` 와 `Low.run_iff_rank` 는 같은 대응을 순위로 나타낸다.
- `Low.goals` 는 이 구간의 단사성, 전사성, 공종성, 순위 보존을 포함한다. 한 번의 전개 보존과 가환성에는 기존 반례가 있다.
- [LowSearch.lean](LowSearch.lean) 의 `Low.agrees` 는 SRO에서 시작하는 Lean 탐색에서도 한도가 충분하면 같은 답을 얻는다는 것을 보인다. `Low.checked` 는 상단에 이르는 10번의 전개를 검사한다.

어느 것도 전역의 감소성이나 공종성을 가정하지 않는다. 이전 구간의 상단 psi_0(W_w + psi_1(w))는 이 구간 내부에 있다.

## (110)에 의한 구성

M의 각 열의 제1성분에 d를 더하는 연산을 shift(d,M)이라 쓴다. P는 뿌리가 하나인 행렬이며 평가값은 psi_0(b)라 하자.

```text
put(P,M) = P ++ (110) ++ shift(2,M)
V(b,x)   = psi_0(b + psi_1(x))
U(P)     = P ++ (110)(210)
```

[Low.lean](Low.lean) 에서 (110)의 자식들이 M의 뿌리들과 순서까지 일치하고 그 평가값의 합이 M의 값 x가 됨을 보였다.
P의 뿌리 이외 열은 새 자식을 얻지 않으며 나중에 붙인 열에 의해 첨자가 바뀌지도 않는다.
따라서 합이 표준형이고 x가 충분히 작을 때 put(P,M)의 값은 V(b,x)다.

[LowStep.lean](LowStep.lean) 와 [LowTree.lean](LowTree.lean) 에서는 빈 행렬, 후속, 극한으로 나누어 모든 전개 결과에 귀납법을 적용한다.

- M이 비어 있으면 P 바로 뒤에 (110)을 붙인다. 순위는 P의 순위를 초과하는 최소 엡실론 수다.
- M의 끝이 (000)이면 끝을 제거한 행렬을 N이라 한다. 전개 시 (110)과 shift(2,N)을 한꺼번에 복제한다.
- 그 외에는 M의 전개와 put이 가환한다. M 전개의 공종성이 V(b,x)로 이어진다.

[LowLimit.lean](LowLimit.lean) 와 [LowCut.lean](LowCut.lean) 에서는 U(P)의 값과 전개를 계산했다.
P에 관한 조건은 `Graft.Seed P b` 와 `Low.Large P (Om one)` 이다. U(P)가 표준 행렬임도 사용한다.

```text
evaluate(U(P)) = psi_0(b + psi_1(W_1))
U(P)[0]        = []
U(P)[n+1]      = put(P,U(P)[n])
evaluate(U(P)[n+1]) = fs(evaluate(U(P)),n)
```

이 경우 첨자가 1 어긋난다. `Low.attach` 에 의하면 U(P) 미만의 어떤 표준 행렬 M에 대해서도 put(P,M)이 표준이며 위 평가식을 만족한다.
P = (000)(111)인 계산 예는 다음과 같다.

| x | V(W_w,x)의 행렬 |
|---|---|
| 0 | (000)(111)(110) |
| w | (000)(111)(110)(200)(300) |
| eps(0) | (000)(111)(110)(200)(310) |
| psi_0(W_w) | (000)(111)(110)(200)(311) |

## (211)에 의한 구성

```text
A(k)    = SRO[k+1]
stem(k) = SRO[k] ++ (111)
piece(M) = (211) ++ shift(3,M)
pack(k,[M1,...,Mr]) = stem(k) ++ piece(M1) ++ ... ++ piece(Mr)
F(k,x) = psi_0(W_(...W_x...))    W를 k+1번 사용
```

[Construction.lean](Construction.lean) 의 `chain_iff` 는 pack이 A(k) 미만의 표준 행렬이 되는 조건을 제시한다.
이는 각 M이 표준이고 어떤 n에 대해 모두 A(k)[n] 이하이며 큰 순서대로 나열된 것과 동치다. 같은 행렬이 연속해도 된다. 이를 행렬 전개 관계만으로 증명했다.

[Groups.lean](Groups.lean) 와 [Terminal.lean](Terminal.lean) 의 평가식에서는 각 M의 평가가 전개 결과까지 증명되어 있고 값 x가 A(k)의 값 미만임을 사용한다.

```text
t = 1 + w^x1 + ... + w^xr
evaluate(pack(k,[M1,...,Mr])) = F(k,w^t)
```

`Groups.all_correct` 에서는 대상보다 작은 모든 행렬에 대한 귀납 가정으로부터 비어 있지 않은 리스트에 대해 이 평가값과 순위가 일치함이 따른다.
이 귀납법은 아직 전역에서 완결되지 않았다.

[Spiral.lean](Spiral.lean) 에서는 끝에 빈 행렬을 하나 더 붙인 경우를 다룬다. m > 0인 전개 결과의 값은 F(k,w^t * m)이며 기본열의 제m항과 일치한다.
[Stem.lean](Stem.lean) 에서는 빈 리스트를 다룬다. k > 0이면 stem(k)를 양의 m개 복사본으로 전개한 결과의 값은 F(k,m)이다.

## 전역 증명에 남은 경우

[Gates.lean](Gates.lean) 의 `complete_of_late` 까지 정리한 바에 따르면 접두사 P는 SRO[k] 또는 pack(k,L)이다.
[Sibling.lean](Sibling.lean) 에서 필요한 짧은 확장의 표준성을 보이고 [LowRange.lean](LowRange.lean) 에서 P 초과 U(P) 이하의 구간을 처리했다.
남은 경우에 나타나는 열은 다음과 같다. Q는 뒤따르는 열들을 나타낸다.

- P ++ (110)(210) ++ Q에서 Q가 비어 있지 않은 경우
- P ++ (110)(220) ++ Q 또는 P ++ (110)(221) ++ Q
- P가 pack일 때 P 바로 뒤가 (111), (200), (210) 중 하나인 경우

이 목록은 필요조건이다. 열을 임의로 연결하면 표준형이 된다는 주장은 포함하지 않는다.
