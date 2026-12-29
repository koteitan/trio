[← Back](../README.md) | [Chinese (Simplified)](Fan-zh-Hans.md) | [Chinese (Traditional)](Fan-zh-Hant.md) | [English](Fan.md) | [Japanese](Fan-ja.md) | [Korean](Fan-ko.md)

# (000)(111)(210)(200)까지의 순위 보존

[앞 구간](Pier-ko.md) | [탐색의 정확성](Locate-ko.md) | [Lean 정리](FanCut.lean)

W_x = psi_x(0), w = omega, U(x) = psi_w(x)라 하자.
상단 M = (000)(111)(210)(200)의 값은 C = psi_0(U(W_w+1))이다.
0부터 C까지 양 끝을 포함한 모든 표준항에 대해 다음을 증명했다.

- Fan.run_iff에 의해 Fan.segment.run?의 출력과 이 구간의 표준 행렬에 대한 ytosk의 Val이 대응한다.
- Fan.rank_val에 의해 출력의 bmsAllL 2 순위는 입력의 Term.val과 일치한다.
- Locate.Fan.rank_iff에 의해 SRO에서 출발한 접두사 탐색도 순위 일치로 특성화된다.

## 상단의 기본열

[MarchLine.lean](MarchLine.lean) 에서 M의 제n전개를 계산했다. P(n)은 (000)에 (111)(210)을 n번 연결한 행렬이다.
R = U(W_w), B = U(W_1)이라 하면

    P(n+1)의 값       = psi_0(R*n+B)
    P(n+1)(111)의 값  = psi_0(R*(n+1))

아랫줄은 C의 기본열 제n+1항이며 윗줄과 P(n+2)의 값 사이에 있다.
[FanTop.lean](FanTop.lean) 는 이 수열과 그 아래의 모든 전개 결과를 다룬다.

## 구간 밖에서 사용할 수 있는 것

[encode_run](LocateExponents.lean) 는 모든 k와 0 < x < C에 대해 F(k,w^x)의 원상을 x의 합의 각 항에서 조립한다. F의 표기는 [탐색 설명](Locate-ko.md)을 참조하라.
[ladder](LocateLimit.lean) 는 공종도가 w인 x <= C에 대해 대응이 입력과 출력 양쪽의 전개 결과에까지 미침을 보인다. 구간 밖의 순위 일치는 별도 증명이 필요하다.

[complete_above_fan](FanGaps.lean) 는 전역 목표를 행렬 모양에 따라 세 경우로 나눈다. 이미 증명한 구간 위에서 각 경우의 Snoc.Ready가 남는다.
