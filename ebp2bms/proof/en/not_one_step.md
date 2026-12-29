[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/not_one_step.md) | [Chinese (Traditional)](../zh-Hant/not_one_step.md) | [English](../en/not_one_step.md) | [Japanese](../ja/not_one_step.md) | [Korean](../ko/not_one_step.md)

# Counterexamples to one-step preservation and commutation with expansion

[Main theorems](../../README.md#main-theorems)

For both $`F`$ and $`E`$, a single expansion can fail to map to a single expansion.
Consequently no uniform reindexing of expansions can make translation commute with expansion.

## Proof

Consider the following two pairs.

```math
\begin{aligned}
X&=\psi_0(\Omega_\omega), & M&=F(X)=(0,0,0)(1,1,1),\cr
Y&=\omega, & N&=F(Y)=(0,0,0)(1,0,0).
\end{aligned}
```

### From terms to matrices

Since $`\mathrm{dom}(\omega)=\omega`$ and $`\omega[0]=0`$, we have $`\Omega_\omega[0]=\psi_0(0)=1`$.
Thus $`X[0]=\psi_0(1)=\omega=Y`$.

In contrast, the last column of $`M`$ has $`t=2`$ and $`p=0`$, so $`M[n]`$ consists of the columns $`(j,j,0)`$ in order for $`j=0,\ldots,n-1`$.

- If $`n\ne 2`$, the number of columns differs from that of $`N`$.
- If $`n=2`$, the last column is $`(1,1,0)`$, whereas $`N`$ ends in $`(1,0,0)`$.

Thus $`M\to N`$ fails. Two steps suffice, as follows.

```math
(0,0,0)(1,1,1)\xrightarrow{\,2\,}
(0,0,0)(1,1,0)\xrightarrow{\,2\,}
(0,0,0)(1,0,0).
```

### From matrices to terms

Since $`M[0]=\varnothing`$, we have $`E(M[0])=0`$.
For every $`n\in\mathbb N`$, however, $`X[n]=\psi_0(\Omega_\omega[n])`$ is a principal term and cannot be $`0`$.
Thus $`E(M)`$ cannot reach $`E(M[0])`$ in one step.

### Reindexing

If some $`\rho:\mathbb N\to\mathbb N`$ satisfied $`F(A[n])=F(A)[\rho(n)]`$ for every nonzero term $`A`$ and every $`n`$, then $`F`$ would preserve single steps. This contradicts the first example.
Similarly, if $`E(B[n])=E(B)[\rho(n)]`$ held for every nonempty matrix $`B`$, it would contradict the second example.

## Lean sources

- [Evaluation of the example](../../lean/Inverse.lean#L389)
- [Reachable in two steps but not in one](../../lean/Inverse.lean#L447)
- [Counterexamples in both directions](../../lean/Inverse/Correspondence.lean#L127)
- [Failure of commutation](../../lean/Inverse/Correspondence.lean#L150)
