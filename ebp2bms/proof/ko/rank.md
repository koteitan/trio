[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/rank.md) | [Chinese (Traditional)](../zh-Hant/rank.md) | [English](../en/rank.md) | [Japanese](../ja/rank.md) | [Korean](../ko/rank.md)

# 전개 순위와 서숫값의 일치

[주요 정리 목록](../../README-ko.md#주요-정리)

$`X\in\mathcal P`$, $`M\in\mathcal M`$ 에 대해 다음이 성립한다.

```math
\mathrm{rk}_{\mathcal M}(F(X))
=\mathrm{rk}_{\mathcal P}(X)
=\lVert X\rVert,\qquad
\mathrm{rk}_{\mathcal M}(M)=\lVert E(M)\rVert.
```

## 증명

정초적인 전개 관계의 순위를 전개 결과들의 순위로부터 재귀적으로 정의한다. 이하에서는 표기를 간단히 하기 위해 두 순위를 모두 $`r`$ 로 쓴다.

- $`A`$ 가 멈춰 있으면 $`r(A)=0`$ 이다.
- 그 외에는 $`r(A)=\sup\{r(B)+1\mid A\to B\}`$ 이다.

따라서 $`A\to^+B`$ 이면 $`r(B)\lt r(A)`$ 이고 $`A\to^*B`$ 이면 $`r(B)\leq r(A)`$ 이다.

$`X`$ 에서 시작하는 전개에 대한 정초 귀납법으로 $`r(F(X))=r(X)`$ 을 보인다.
모든 $`X\to Y`$ 에 대해 $`r(F(Y))=r(Y)`$ 을 가정한다.

### 행렬의 순위가 항의 순위 이하임

$`F(X)\to N`$ 을 임의로 택한다. [공종성](cofinal.md)에 의해 $`X\to Y`$ 이고 $`F(Y)\to^*N`$ 인 $`Y`$ 가 존재한다. 따라서 다음이 성립한다.

```math
r(N)+1\leq r(F(Y))+1=r(Y)+1\leq r(X).
```

모든 $`N`$ 에 대해 상한을 취하면 $`r(F(X))\leq r(X)`$ 이다.

### 항의 순위가 행렬의 순위 이하임

$`X\to Y`$ 를 임의로 택한다. [도달 관계의 일치](reach.md)에 의해 $`F(X)\to^+F(Y)`$ 이다. 따라서 다음이 성립한다.

```math
r(Y)+1=r(F(Y))+1\leq r(F(X)).
```

모든 $`Y`$ 에 대해 상한을 취하면 $`r(X)\leq r(F(X))`$ 이다. 두 부등식에 의해 순위가 일치한다.

### 항이 나타내는 서수와의 일치

가산 표준항의 구성에 관한 두 가지 알려진 성질을 쓴다. 표준항의 순서는 서숫값의 대소와 일치하며 $`\alpha\lt \lVert X\rVert`$ 이면 $`\lVert Y\rVert=\alpha`$ 인 표준항 $`Y\lt X`$ 가 있다.

$`X`$ 에서 시작하는 전개에 대한 정초 귀납법으로 $`r(X)=\lVert X\rVert`$ 을 보인다.

- $`X=0`$ 이면 양변 모두 $`0`$ 이다.
- $`X\ne 0`$ 이라 하자.
  - 모든 $`n`$ 에 대해 $`r(X[n])=\lVert X[n]\rVert\lt \lVert X\rVert`$ 이다. 후속 서수들의 상한을 취하면 $`r(X)\leq\lVert X\rVert`$ 이다.
  - 임의의 $`\alpha\lt \lVert X\rVert`$ 에 대해 위 성질로 $`Y\lt X`$ 를 택한다. 기본열의 공종성에 의해 $`Y\leq X[n]`$ 인 $`n`$ 이 있다. 따라서 $`\alpha=\lVert Y\rVert\leq\lVert X[n]\rVert=r(X[n])\lt r(X)`$ 이다. 이것이 모든 $`\alpha\lt \lVert X\rVert`$ 에 대해 성립하므로 $`\lVert X\rVert\leq r(X)`$ 이다.

마지막으로 $`X=E(M)`$ 을 대입하고 $`F(E(M))=M`$ 을 사용한다.

## Lean 링크

- [행렬의 전개 규약 차이와 순위](../../lean/Inverse.lean#L232)
- [두 부등식에 의한 순위 보존](../../lean/Inverse.lean#L579)
- [순위와 서숫값의 일치](../../lean/Inverse/Correspondence.lean#L115)
- [가산 표준항의 순위와 서숫값](https://github.com/koteitan/googology-lean/blob/main/Googology/Notation/ExBuchholz/RankVal.lean#L26)
