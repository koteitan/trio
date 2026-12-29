[← Back](../README.md) | [Chinese (Simplified)](Grove-zh-Hans.md) | [Chinese (Traditional)](Grove-zh-Hant.md) | [English](Grove.md) | [Japanese](Grove-ja.md) | [Korean](Grove-ko.md)

# 000 111 210 200 111 210까지의 역함수와 순위 보존

[전역에서 남은 입력 항](Width-ko.md) | [A(w+1) 이하에서 한 단계 더 진행](OmegaBundle-ko.md) | [앞 구간](Weak-ko.md) | [구간 정리](GroveCap.lean) | [항을 나누어 변환하는 함수](GroveConvert.lean) | [전역의 과제](Forest.lean)

행렬의 한 열을 세 자리로 쓴다. w는 omega, W_i는 psi_i(0), U(x)는 psi_w(x)라 하자.

    F = 000 111 210 200
    t = U(W_w + 1)
    D = F 111 210
    c = psi_0(t + U(W_1))

[Diagonal.run_iff](GroveCap.lean) 에 의해 구간용 역함수는 D 이하의 표준 행렬을 ytosk의 Val에 따라 0 이상 c 이하의 표준항에 대응시킨다. 양 끝을 포함한다.
같은 파일의 rank_val로 출력 행렬의 bmsAllL 2에서의 순위와 입력 항의 Term.val의 일치를 보였다.
locate_iff_rank는 입력 항이 c 이하이거나 후보 행렬이 D 이하면 접두사 탐색이 그 행렬을 반환하는 것과 순위 일치가 동치임을 보인다.

## 입력을 나누어 변환하기

입력이 다음 모양이면 각 x_i를 따로 변환할 수 있다.

    psi_0(t + U(x_1) + ... + U(x_k))

각 x_i는 W_1 미만이라 하자. [valid_iff](GroveConvert.lean) 에 의해 위 항이 표준형일 필요충분조건은 다음 두 가지다.

1. 모든 x_i가 표준항이고 x_i < c이다.
2. x_1 >= ... >= x_k이다. 같은 값이 이어져도 된다.

[convert?](GroveConvert.lean) 는 이 조건을 검사한다. 만족하면 F에서 시작하여 각 x_i에 대해 111 한 열을 놓고 x_i의 원상의 모든 열의 제1성분을 2 늘려 이어 붙인다.

```lean
import Inverse.GroveConvert
open Ytosk Ytosk.T Ytosk.Inverse.Grove.Diagonal

#eval convert? [one,z]
-- some [(0,0,0),(1,1,1),(2,1,0),(2,0,0),(1,1,1),(2,0,0),(1,1,1)]
#eval convert? [z,one]
-- none
```

convert_spec은 구간용 역함수와의 일치, convert_rank는 순위 보존, Valid.search는 접두사 탐색과의 일치를 준다.
[조립의 증명](GroveAssembly.lean)에서는 작은 행렬을 몇 번이든 복사할 수 있음을 이용하여 출력 전체가 표준 행렬이 됨을 보였다.

## 상단에서의 전개

M[n]은 BM4에서 복사 횟수가 n인 전개를 나타낸다.

| M | 값 |
|---|---|
| F | psi_0(t) |
| F 110 221 320 300 220 | psi_0(t + W_2) |
| F 111 | psi_0(t + W_w) |
| F 뒤에 111을 n개 | psi_0(t + W_w * n) |
| F 111 200 | psi_0(t + U(1)) |
| D | c |

- [GroveTower](GroveTower.lean) 에서는 220의 전개에서 깊이만 늘어나는 네 열의 복사본을 다룬다. b(0) = 0, b(n+1) = psi_1(t + b(n))이라 하면 제n전개의 값은 psi_0(t + b(n))이다. [GroveCut](GroveCut.lean) 의 line_run은 이 행렬을 접두사 탐색으로 얻는다.
- [GroveHigh](GroveHigh.lean) 에서는 111 전개에서 깊이와 첨자가 함께 늘어난다. 제n+2전개의 값은 psi_0(t + psi_(n+1)(t))이다. 제0전개는 빈 행렬, 제1전개는 F다.
- [GroveMarkers](GroveMarkers.lean) 의 expansion과 fs_eq에 의해 F 111 200의 제n전개는 F에 111을 n개 붙인 것이며 값은 기본열의 제n항과 일치한다.
- [GroveCap](GroveCap.lean) 의 iter_tree는 D[n+1]의 값이 a(n)임을 보인다. 여기서 a(0) = psi_0(t + W_w), a(n+1) = psi_0(t + U(a(n)))이다. iter_run은 a(n)의 원상이 D[n+1]임을 보인다.

## 전역에 남은 조건

[GroveStandard](GroveStandard.lean) 의 Peak.rule은 첫 부분을 F로 고정하지 않고 조건을 만족하는 첫 부분 뒤에 110 221 320 300 220을 붙이는 경우를 다룬다.
[Diagonal.complete_above](GroveCap.lean) 에 의해 전역 목표 Forest.Complete는 다음 명제와 동치다.

    모든 표준 행렬 B에 대해 B보다 작은 행렬의 증명이 있고
    Weak.Blocks.Pending Peak.rule B이고 rank D < rank B이면
    evaluate B가 표준항이고 rank B = BMRank.value (evaluate B)가 성립한다.

이 마지막 일반 명제는 아직 증명되지 않았다.
