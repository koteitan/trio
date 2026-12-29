[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/not_one_step.md) | [Chinese (Traditional)](../zh-Hant/not_one_step.md) | [English](../en/not_one_step.md) | [Japanese](../ja/not_one_step.md) | [Korean](../ko/not_one_step.md)

# 한 단계의 보존과 전개와의 가환성에 대한 반례

[주요 정리 목록](../../README-ko.md#주요-정리)

$`F`$ 와 $`E`$ 어느 쪽도 한 번의 전개를 항상 한 번의 전개로 옮기지는 않는다.
따라서 전개 첨자를 일률적으로 바꾸어 번역과 전개가 가환하게 만들 수도 없다.

## 증명

다음 두 쌍을 사용한다.

```math
\begin{aligned}
X&=\psi_0(\Omega_\omega), & M&=F(X)=(0,0,0)(1,1,1),\cr
Y&=\omega, & N&=F(Y)=(0,0,0)(1,0,0).
\end{aligned}
```

### 항에서 행렬로

$`\mathrm{dom}(\omega)=\omega`$, $`\omega[0]=0`$ 이므로 $`\Omega_\omega[0]=\psi_0(0)=1`$ 이다.
따라서 $`X[0]=\psi_0(1)=\omega=Y`$ 이다.

한편 $`M`$ 의 마지막 열에서 $`t=2`$, $`p=0`$ 이므로 $`M[n]`$ 은 $`(j,j,0)`$ 를 $`j=0,\ldots,n-1`$ 순으로 나열한 행렬이다.

- $`n\ne 2`$ 이면 열 개수가 $`N`$ 와 다르다.
- $`n=2`$ 이면 끝이 $`(1,1,0)`$ 이므로 $`N`$ 의 끝 $`(1,0,0)`$ 와 다르다.

따라서 $`M\to N`$ 은 성립하지 않는다. 다음과 같이 두 단계로는 도달할 수 있다.

```math
(0,0,0)(1,1,1)\xrightarrow{\,2\,}
(0,0,0)(1,1,0)\xrightarrow{\,2\,}
(0,0,0)(1,0,0).
```

### 행렬에서 항으로

$`M[0]=\varnothing`$ 이므로 $`E(M[0])=0`$ 이다.
한편 임의의 $`n\in\mathbb N`$ 에 대해 $`X[n]=\psi_0(\Omega_\omega[n])`$ 은 주항이므로 $`0`$ 이 될 수 없다.
따라서 $`E(M)`$ 에서 한 단계로 $`E(M[0])`$ 에 도달할 수 없다.

### 첨자의 변경

만약 $`\rho:\mathbb N\to\mathbb N`$ 에 의해 모든 영이 아닌 항 $`A`$ 와 $`n`$ 에 대해 $`F(A[n])=F(A)[\rho(n)]`$ 이 성립하면 $`F`$ 는 한 단계를 보존한다. 이는 첫 번째 반례에 모순이다.
마찬가지로 비어 있지 않은 모든 행렬 $`B`$ 에 대해 $`E(B[n])=E(B)[\rho(n)]`$ 이 성립한다고 가정하면 두 번째 반례에 모순이다.

## Lean 링크

- [구체적인 예의 평가](../../lean/Inverse.lean#L389)
- [한 단계로는 도달하지 못하지만 두 단계로는 도달함](../../lean/Inverse.lean#L447)
- [양방향 반례](../../lean/Inverse/Correspondence.lean#L127)
- [가환성의 부정](../../lean/Inverse/Correspondence.lean#L150)
