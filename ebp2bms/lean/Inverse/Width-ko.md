[← Back](../README.md) | [Chinese (Simplified)](Width-zh-Hans.md) | [Chinese (Traditional)](Width-zh-Hant.md) | [English](Width.md) | [Japanese](Width-ja.md) | [Korean](Width-ko.md)

# 순위 일치와 역함수의 전역성

[순위의 기초](Rank-ko.md) | [원래 변환의 범위](Shield-ko.md) | [상계 증명](WidthAgreement.lean) | [기본열에 의한 판정](WidthClosure.lean)

[Common.complete_iff_agreement](WidthAgreement.lean) 에서 다음 두 명제가 동치임을 보였다.

1. 모든 가산 표준항에 ytosk 평가의 원상이 정확히 하나 있고 모든 표준 행렬이 상에 들어가며 순위가 보존된다.
2. 표준 행렬 M과 가산 표준항 a의 순위가 같으면 M의 ytosk 값은 a다.

대상 행렬은 SRO 미만이다. 2를 Agreement라 한다. 2 자체는 미증명이다. 기존의 [Common.complete_iff](Common.lean) 에서 따로 부과한 순서형의 상계는 2에서 따른다.

## 어디서 상계를 얻는가

행렬 쪽 순서형을 H, 항 쪽을 L이라 하자. H가 L보다 크면 순위가 정확히 L인 표준 행렬 M이 있다. M의 전개 결과 M[n]은 모두 순위가 L 미만이므로 Agreement에 의해 M[n]의 순위는 그 평가값이 나타내는 서수와 같다.

여기서 [Width.marker](WidthExpand.lean) 를 사용한다. M의 길이를 m이라 놓는다.

    W(x) = psi_x(0)
    k = m * (3 + 2*m) + 2 + 2*m
    evaluate(M[n]) < psi_0(W^(k+2)(1))

우변의 위첨자는 반복 횟수다. 이 부등식은 복사 횟수 n과 무관하며 평가의 감소성도 표준성도 가정하지 않는다. 우변이 L 미만의 표준항이므로 M[n]의 순위에 1을 더한 것들의 상한도 L 미만이 된다. 이는 M의 순위가 L인 것에 모순이다. 역방향 L <= H는 [Common.lower](Common.lean) 에 의한다.

## 복사 횟수와 무관한 이유

[Width.depth](Width.lean) 는 합에 나타나는 각 항의 첨자를 재귀적으로 따라갈 때의 최대 단계 수다. 인수 내부는 따로 다룬다. 표준화 sf로 이 단계 수는 늘지 않는다. 모든 열의 첨자 v가 k단계 이하이면 [deep](Width.lean) 에 의해 평가 결과의 인수 내부까지 k+1단계 이하가 된다.

- [WidthEdge](WidthEdge.lean) 는 v의 의존 대상을 부모, 상승 대상, 연결부의 자식을 거친 손자로 나눈다. 상계에 1을 더해야 하는 것은 손자를 읽을 때뿐이다.
- [WidthPrefix](WidthPrefix.lean) 는 복사하지 않는 맨 앞부분으로 돌아가는 횟수를 의존 순위의 감소로 제한한다.
- [WidthGate](WidthGate.lean) 와 [WidthCopy](WidthCopy.lean) 는 행의 값을 옮기는 복사를 다룬다. 새 뿌리의 첨자가 조상에 의해 올라갈 때 그 조상이 읽는 손자의 제2성분은 조상의 것보다 작다. 이것이 복사본마다 깊이가 1씩 증가하는 것을 막는다.
- [WidthHorizontal](WidthHorizontal.lean) 는 값을 옮기지 않는 복사를 다룬다. 다음 복사본을 읽는 것은 첨자 상승 시뿐이다. 원래 행렬에서 복사 원본의 막내 자식은 연결부의 자식이 아니다. 따라서 뿌리가 읽는 손자에서 같은 높이로 다음 뿌리에 돌아갈 수 없다.

## 서수를 사용하지 않는 남은 명제

w를 omega, W_i를 psi_i(0), U(x)를 psi_w(x)라 쓴다.

    t = U(W_w + 1)
    c = psi_0(t + U(W_1))
    d = psi_1(t + W_2)

[Width.critical](WidthShape.lean) 는 a가 c보다 큰 단일 항 psi_0(b)이며 b의 모든 덧셈 단위가 d보다 엄밀히 큰지 판정한다. 최초의 불일치가 있다면 이 판정을 통과하는 항에서 일어난다. 그 이유는 최초 불일치 직전까지 인수의 모든 덧셈 단위가 d 이상인 단일 항들이 공종으로 존재하기 때문이다. 후보의 마지막 덧셈 단위가 d 이하이면 그것을 제거한 곳에서 후보까지의 사이에 그런 단일 항이 하나도 들어가지 않는다.

[Width.closure_iff](WidthClosure.lean) 에 의해 다음 명제는 전역 목표와 동치다.

> 위 판정을 통과하는 가산 표준항 a와 표준 행렬 M을 임의로 택한다. a의 기본열의 각 항이 M보다 사전식으로 작은 표준 행렬의 값으로 나타난다면 a는 M 이하의 어딘가에서 나타난다.

각 기본열 항을 나타내는 행렬은 따로 선택해도 된다. M 바로 아래의 전개 결과로 한정하지 않는다. 원상의 유일성을 가정할 필요도 없다.
