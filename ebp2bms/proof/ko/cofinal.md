[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/cofinal.md) | [Chinese (Traditional)](../zh-Hant/cofinal.md) | [English](../en/cofinal.md) | [Japanese](../ja/cofinal.md) | [Korean](../ko/cofinal.md)

# 양방향 공종성

[주요 정리 목록](../../README-ko.md#주요-정리)

$`X,Y\in\mathcal P`$, $`M,N\in\mathcal M`$ 라 하자. 다음 두 명제가 성립한다.

- $`F(X)\to N`$ 이면 어떤 $`Y`$ 에 대해 $`X\to Y`$ 이고 $`F(Y)\to^*N`$ 이다.
- $`E(M)\to Y`$ 이면 어떤 $`N`$ 에 대해 $`M\to N`$ 이고 $`E(N)\to^*Y`$ 이다.

즉 번역한 뒤 한 단계 나아간 지점에는, 번역하기 전에 한 단계 나아가서 번역한 뒤 거기서 유한 번 더 진행해도 도달할 수 있다.

## 증명

### 항에서 행렬로

$`F(X)\to N`$ 라 하자. $`Z=E(N)`$ 라 놓는다. [전단사](equivalence.md)와 [감소성](complete.md)에서 다음을 얻는다.

```math
F(Z)=N,\qquad Z\lt E(F(X))=X.
```

기본열의 공종성에 의해 $`Z\leq X[n]`$ 인 $`n`$ 을 택한다. $`Y=X[n]`$ 라 놓으면 $`X\to Y`$ 이다.

- $`Z=Y`$ 이면 $`F(Y)=N`$ 이므로 0단계로 도달한다.
- $`Z\lt Y`$ 이면 [도달 관계의 일치](reach.md)에서 $`F(Y)\to^+F(Z)=N`$ 을 얻는다.

### 행렬에서 항으로

$`E(M)\to Y`$ 라 하자. [도달 관계의 일치](reach.md)와 $`F(E(M))=M`$ 에서 $`M\to^+F(Y)`$ 이 따른다.
길이가 양수인 경로이므로 첫 단계를 분리할 수 있다.

```math
M\to N\to^*F(Y).
```

- $`N=F(Y)`$ 이면 $`E(N)=Y`$ 이다.
- $`N\to^+F(Y)`$ 이면 도달 관계의 일치를 다시 적용하여 $`E(N)\to^+E(F(Y))=Y`$ 을 얻는다.

어느 경우에나 $`E(N)\to^*Y`$ 이다.

## Lean 링크

- [항의 기본열에서 전개 결과를 선택하는 보조정리](../../lean/Inverse.lean#L562)
- [양방향 공종성](../../lean/Inverse/Correspondence.lean#L101)
