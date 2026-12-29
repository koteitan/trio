[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/order.md) | [Chinese (Traditional)](../zh-Hant/order.md) | [English](../en/order.md) | [Japanese](../ja/order.md) | [Korean](../ko/order.md)

# 순서의 일치

[주요 정리 목록](../../README-ko.md#주요-정리)

$`M,N\in\mathcal M`$ 및 $`X,Y\in\mathcal P`$ 에 대해 다음이 성립한다.

```math
M\lt _{\mathrm{lex}}N\iff E(M)\lt E(N),\qquad
X\lt Y\iff F(X)\lt _{\mathrm{lex}}F(Y).
```

## 증명

### 사전식 순서에서 더 작은 행렬에 도달할 수 있음

$`M\lt _{\mathrm{lex}}N`$ 라 하자. $`N`$ 에서 시작하는 전개에 대한 정초 귀납법을 사용한다.

- $`M=\varnothing`$ 이면 $`N\ne\varnothing`$ 이다. 복사 횟수가 $`1`$ 인 전개로 마지막 열을 하나씩 제거하면 유한 번 만에 $`M`$ 에 도달한다.
- $`M\ne\varnothing`$ 이면 트리오 수열의 사전식 순서에 대한 공종성에 의해 $`M\leq_{\mathrm{lex}}N[n]`$ 인 $`n`$ 이 존재한다.
  - $`M=N[n]`$ 이면 한 단계로 도달한다.
  - $`M\lt _{\mathrm{lex}}N[n]`$ 이면 귀납 가정에 의해 $`N[n]\to^+M`$ 이다. 맨 앞에 $`N\to N[n]`$ 을 붙인다.

여기서 쓰는 공종성은 열을 사전식으로 비교할 때의 성질이며 $`E`$ 의 단조성을 전제하지 않는다.

### 평가에 의한 순서 보존

얻어진 경로 $`N\to^+M`$ 의 각 단계에 [감소성](complete.md)을 적용하면 $`E(M)\lt E(N)`$ 이다.
반대로 $`E(M)\lt E(N)`$ 이라 하자. $`M=N`$ 이면 값이 같고 $`N\lt _{\mathrm{lex}}M`$ 이면 앞의 결과에 의해 $`E(N)\lt E(M)`$ 이다. 두 경우 모두 모순이므로 사전식 순서의 삼분법에 의해 $`M\lt _{\mathrm{lex}}N`$ 이다.

특히 $`E(M)=E(N)`$ 이면 $`M=N`$ 이다. 이 유일성은 $`F`$ 를 쓰지 않고 얻었다.
마지막으로 [탐색의 정확성](graph.md)에 의해 $`E(F(X))=X`$ 과 $`E(F(Y))=Y`$ 을 대입하면 항에서 행렬로 가는 명제도 따른다.

## Lean 링크

- [사전식 순서로부터 전개 경로 구성](../../../Ytosk/lean/Ytosk/V3Order.lean#L155)
- [평가의 엄밀한 단조성과 유일성](../../lean/Inverse.lean#L308)
- [번역과 사전식 순서](../../lean/Inverse/Correspondence.lean#L85)
