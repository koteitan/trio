[← Back](../README.md) | [Chinese (Simplified)](Levels-zh-Hans.md) | [Chinese (Traditional)](Levels-zh-Hant.md) | [English](Levels.md) | [Japanese](Levels-ja.md) | [Korean](Levels-ko.md)

# 유한 첨자의 중첩과 순위 보존

[첫 분기](Branches-ko.md) | [순위의 정의](../../../rank.md) | [Lean 예시](RidgeExamples.lean)

여기서는 W_a = psi_a(0), w는 최소 무한 서수, P = (000)(111)이라 한다.
끝의 인수 x를 바꾸어 얻는 항을 V(x) = psi_0(W_w + psi_1(x))라 쓴다.

## 역함수를 증명한 구간

| 상단 | 행렬 | 역함수 |
|---|---|---|
| V(W_1) | P (110)(210) | [Low.segment](LowCut.lean) |
| V(W_2) | P (110)(220) | [Woods.segment](WoodCut.lean) |
| V(W_3) | P (110)(220)(330) | [Levels.segment](LevelCut.lean) |

각 행에서 0부터 상단까지 양 끝을 포함한 전체 구간에 대해 표준 행렬로의 전단사, 공종성, 순위 보존을 증명했다.
단사성에는 행렬의 ytosk 평가값의 유일성을 쓴다. 전사성과 순위 보존에는 각 점 아래의 감소성과 공종성을 쓴다.
행렬의 순위는 googology-lean의 bmsAllL 2의 순위다. 전역의 Desc3나 EvalCof는 가정하지 않는다.
한 번의 전개 보존과 가환성에는 [반례](../README-ko.md)가 있다.

[LevelCut.lean](LevelCut.lean) 의 Levels.run_iff와 Levels.run_iff_rank를 쓰면
구간 안에서 segment.run?가 M을 반환하는지 평가 관계로도 순위로도 판정할 수 있다.
Levels.search_iff에 의해 SRO에서 시작한 탐색도 유한한 한도에서 같은 행렬을 반환한다.
구간 밖에서 segment.run?의 none은 거기서 대응이 있는지에 대해 정보를 주지 않는다.

## 행렬에서 항을 다시 읽기

[Woods.lean](Woods.lean) 는 첨자 1, [Levels.lean](Levels.lean) 는 임의의 양의 유한 첨자를 다룬다.
Word(d,M,t)를 다음 규칙으로 만든다. shift는 모든 열의 제1성분을 d만큼 늘린다.

- 행렬 A와 그 모든 전개 결과에 대해 평가의 정확성이 증명되었고 A의 값이 x이면 Word(d,shift(d,A),x)이다.
- Word(d+1,L,x)와 Word(d,R,y)가 성립하고 i > 0이면 Word(d,(d,i,0) ++ L ++ R,psi_i(x) + y)이다.

[LevelPath.lean](LevelPath.lean) 의 read는 이 열 묶음을 더 큰 행렬 안에서 읽는다.
첫째 행의 부모는 자식의 범위를 정한다. 둘째 행의 부모로 가면 값이 정확히 1 줄어드므로
제3성분이 0이고 첨자 변경도 일어나지 않는 곳의 첨자는 i가 된다.

[LevelResolve.lean](LevelResolve.lean) 의 correct에 의하면
Word(1,M,t)이고 P ++ M이 표준이며 psi_0(W_w + t)가 표준이면 P ++ M의 평가값과 순위가 이 항에 일치한다.
일반형에서는 P를 Graft.Seed 조건을 만족하는 행렬로 바꿀 수 있다.
[LevelRange.lean](LevelRange.lean) 의 exhaust는 P보다 크고 이 모양의 행렬 이하인 뿌리 하나의 표준 행렬을 같은 규칙으로 나타낼 수 있음을 보인다.

## 복제 시작점과 기본열

[LevelSpan.lean](LevelSpan.lean) 에서는 끝이 (d,r+2,0)일 때
둘째 행의 부모 (k,r+1,0)부터 마지막 열 직전까지를 C, 그 앞을 B라 한다.
항에서 C에 대응하는 부분을 H라 쓴다. 끝을 변수로 놓은 인수 하나짜리 식이다.

- 행렬의 n복사 전개는 B에 C를 n개 연결한다. j번째는 j = 0부터 세고 제1성분에 j*(d-k)를 더한다.
- 각 복사본은 H를 한 번 적용한다. Span.iterate는 n개의 복사본이 H^n(0)을 나타냄을 보인다.
- Span.diagonal에 의해 H(W_(r+2))의 기본열 제n항은 H^(n+1)(0)이다.
  바깥 식은 이 기본열을 보존한다. 0복사는 1복사보다 작으므로 1복사 이후의 공종성으로 충분하다.

## 표준화가 필요한 지점

P (110)(220)(330)을 그대로 읽으면 psi_1(psi_2(W_3))이 나타난다.
이 부분은 비표준이고 ytosk의 sf가 이를 psi_1(W_3)으로 고친다.
[LevelNormal.lean](LevelNormal.lean) 의 not_ot와 normal은 두 사실을 모두 검사한다.
이 지점에서는 첨자의 어긋남이 사라져 n = 0까지 포함하여 전개 값이 V(W_3)의 기본열 제n항과 같다.

[Staircase.lean](Staircase.lean) 의 erase와 flight_read는
이 여분의 첨자를 지우는 계산을 임의의 길이로 확장한다.
[Ridge.lean](Ridge.lean) 와 [RidgePath.lean](RidgePath.lean) 에서 다음을 증명했다.

```text
Q       = P (110)(221)
eval(Q) = V(W_w)
Q[n]    = P (110)(220)...(n,n,0)
eval(Q[n]) = V(W_n) = fs(V(W_w),n)   (n >= 2)
```

Q[0]은 P, Q[1]은 P (110)이다. 모든 n에서 평가값이 감소하며 전개 결과들은 공종이다.
Q와 Q[n]에는 SRO에서의 탐색으로도 도달할 수 있다. Ridge.pass는 Q에서 Criterion.Test를 증명한다.
Q의 순위 보존을 얻으려면 이 전개 결과들 아래의 구간에서도 증명이 필요하다.

[LevelGaps.lean](LevelGaps.lean) 의 complete_of_later는 일반적인 접두사에 대해
길이 4 이상의 계단까지의 구간, (110)(221) 이후 가지, pack 직후의 (111), (200), (210)으로 남은 경우를 좁힌다.
