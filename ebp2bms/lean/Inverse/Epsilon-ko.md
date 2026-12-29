[← Back](../README.md) | [Chinese (Simplified)](Epsilon-zh-Hans.md) | [Chinese (Traditional)](Epsilon-zh-Hant.md) | [English](Epsilon.md) | [Japanese](Epsilon-ja.md) | [Korean](Epsilon-ko.md)

# 행렬만으로 w의 거듭제곱과 로그 계산하기

[순위의 정의](Rank-ko.md) | [Lean 계산 절차](Principal.lean) | [순위의 증명](Epsilon.lean) | [ψ 쪽 증명](Logarithm.lean)

아래에서는 SRO 미만의 표준 3행 행렬을 다룬다. B는 BM4의 순위, w는 최소 무한 서수다.
뿌리는 제1성분이 0인 열이다. 뿌리가 하나인 행렬 A에 대해 I(A)는 A보다 작은 뿌리 하나의 표준 행렬만으로 측정한 순위이며 B(A) = w^I(A)이다.

## 전역에서 증명한 식

```text
B(power M)     = w^B(M)
B(logarithm A) = I(A)
logarithm (power M) = M
power (logarithm A) = A
```

M은 빈 행렬이어도 되고 뿌리가 여러 개여도 된다. A는 뿌리가 하나인 행렬이다.
두 계산에서 얻는 행렬은 표준형이다. Lean 정리는 `power_spec`, `log_spec`, `log_pow`, `pow_log` 이다.
이 증명들에서는 ytosk 평가값에 관한 추측을 쓰지 않는다.

### 예시

| M | power M |
|---|---|
| 빈 행렬 | (000) |
| (000) | (000)(100) |
| (000)(000) | (000)(100)(100) |
| (000)(110) | (000)(110) |
| (000)(110)(000) | (000)(110)(100) |
| (000)(110)(100) | (000)(110)(100)(210)(200) |

예시의 넷째 행을 P라 하면 B(P) = eps(0)이다. 다섯째 행의 좌변은 eps(0)+1, 우변은 eps(0)*w다.
여섯째 행의 좌변은 eps(0)*w이며 맨 앞에 eps(0)을 더해도 변하지 않는다.

## 증명의 요점

P 뒤에 N의 모든 열의 제1성분을 1씩 늘린 것을 놓는다. 이를 graft(P,N)이라 쓴다.
P의 뿌리가 하나이고 P와 N과 결과가 모두 표준형일 때

```text
I(graft(P,N)) = I(P) + B(N)
```

가 된다. 이것이 `index_graft` 이다. N의 끝이 (000)이면 좌변의 행렬은 (100)으로 끝나며 양변이 1씩 증가한다. 그 밖의 비어 있지 않은 N에서는 전개가 graft 안으로 들어간다. 모든 전개 결과의 뿌리가 하나이므로 양변에 같은 상한 식을 적용할 수 있다.

B(M)이 엡실론 수, 즉 w^B(M) = B(M)이 될 필요충분조건은 다음 세 가지다(`iff_large`).

- 뿌리가 하나다.
- 길이가 2 이상이다.
- (100)이 어디에도 없다.

P 끝에 (110)을 붙인 표준형을 diag(P)라 하자. 전개 결과들의 순위는 0부터 시작해 x를 w^(I(P)+x)로 바꾸는 수열이다. 따라서 B(diag(P))는 I(P)를 초과하는 최소 엡실론 수다(`diag_fixed` 와 `least`).
(100)이 처음 나타나는 곳을 경계로 잡은 행렬의 순위는 이런 P와 diag(P)의 순위 사이에 들어가므로 엡실론 수가 될 수 없다. 반대로 (100)을 포함하지 않고 끝이 (110)도 아니면 2개 이상의 복사본으로 전개한 결과에서도 위 세 조건이 보존된다. 여기에 정초 귀납법을 쓴다.

위 세 조건을 만족하는 행렬만 작은 순서대로 세어 M보다 작은 것들에 관한 순위를 J(M)이라 하면

```text
B(M) = eps(J(M))
J(M) = sup { J(N)+1 | N < M 이고 N이 세 조건을 만족함 }
```

이다(`number_rank`, `number_eq`). 끝에 (110) 한 열을 붙이면 J는 1 증가한다(`number_step`).

## ψ 쪽과의 연결

가산 표준항 t에 대해 ytosk의 `omega t` 의 서숫값이 w^(t의 서숫값)와 같음을 `Logarithm.value_omega` 로 증명했다.
단일 항 psi_0(b)를 받으면 `Logarithm.exponent b` 가 그 지수를 반환한다.
b가 W_1 이상이면 b를 W_1 이상인 부분 p와 나머지 r로 나눈다. r의 첫 항이 psi_0(p)보다 크면 r, 그렇지 않으면 psi_0(p)+r가 답이다.

같은 순위의 행렬을 선택하는 `Common.convert` 에 대해서는 대응하는 행렬이 있는 범위에서
`convert(omega t) = power(convert t)` 가 성립한다(`Principal.convert`).
이 범위에 t가 들어가는 것과 omega t가 들어가는 것도 동치다(`Principal.domain`).

행렬의 순위와 ytosk 평가값이 전역에서 일치하는지는 남은 문제다. M에서 일치한다면 power M에서 일치하는 것은
`evaluate(power M) = omega(evaluate M)` 와 동치다(`correct_power`).

## SRO의 세 번째 단계

[행렬의 모양](Third.lean) | [부모와 자식의 관계](Runs.lean) | [평가](Cascade.lean) | [역탐색](Path.lean) | [접미부](Peel.lean)

```text
A = SRO[k+1]
B = A[n+1]
F(x) = psi_0(W_(...W_x...))   단, W를 k+1번 사용
evaluate(B) = F^(n+1)(w^2)
evaluate(B[m]) = F^(n+1)(w*m) = fs(evaluate(B),m)    (m > 0)
B[0] = A[n]
```

여기서 F의 거듭제곱은 반복이다. k,n은 임의의 자연수다. 양의 m에 대해 Lean의 역탐색은 이 항에서 B[m]을 반환한다(`Third.hits`).
B에서의 감소성과 공종성도 성립한다. 이것이 B의 모든 자손에서 순위 보존이 증명됐음을 뜻하지는 않는다.
