[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/reach.md) | [Chinese (Traditional)](../zh-Hant/reach.md) | [English](../en/reach.md) | [Japanese](../ja/reach.md) | [Korean](../ko/reach.md)

# 유한 번의 전개에 의한 도달 관계의 일치

[주요 정리 목록](../../README-ko.md#주요-정리)

$`X,Y\in\mathcal P`$, $`M,N\in\mathcal M`$ 이라 하자.

```math
X\to^+Y\iff F(X)\to^+F(Y),\qquad
M\to^+N\iff E(M)\to^+E(N).
```

## 증명

### 항의 도달 관계

$`X\to^+Y`$ 이면 전개할 때마다 항이 엄밀히 감소하므로 $`Y\lt X`$ 이다.
반대로 $`Y\lt X`$ 라 하고 $`X`$ 에 대한 정초 귀납법을 적용한다. 기본열의 공종성으로 $`Y\leq X[n]`$ 인 $`n`$ 을 택한다.

- $`Y=X[n]`$ 이면 $`X\to Y`$ 이다.
- $`Y\lt X[n]`$ 이면 $`X[n]\lt X`$ 이므로 귀납 가정에서 $`X[n]\to^+Y`$ 을 얻는다. 맨 앞에 $`X\to X[n]`$ 을 붙인다.

따라서 $`X\to^+Y\iff Y\lt X`$ 이다.

### 행렬의 도달 관계

$`M\to^+N`$ 이면 [감소성](complete.md)으로부터 $`E(N)\lt E(M)`$ 이다.
반대로 $`E(N)\lt E(M)`$ 이면 [순서의 일치](order.md)에 의해 $`N\lt _{\mathrm{lex}}M`$ 이고, 그 증명에서 구성한 경로에 의해 $`M\to^+N`$ 이다.

### 두 관계의 비교

이상에서 $`M\to^+N\iff E(N)\lt E(M)\iff E(M)\to^+E(N)`$ 이다.
$`M=F(X)`$, $`N=F(Y)`$ 이라 놓고 [왕복 등식](equivalence.md)을 사용하면 다른 방향도 따른다.
이 논증은 두 경로의 길이가 같을 것을 요구하지 않는다.

## Lean 링크

- [행렬의 도달 관계](../../lean/Inverse.lean#L514)
- [항의 도달 관계](../../lean/Inverse.lean#L536)
- [항에서 행렬로](../../lean/Inverse/Correspondence.lean#L81)
- [행렬에서 항으로](../../lean/Inverse/Correspondence.lean#L97)
