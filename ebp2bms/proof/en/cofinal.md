[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/cofinal.md) | [Chinese (Traditional)](../zh-Hant/cofinal.md) | [English](../en/cofinal.md) | [Japanese](../ja/cofinal.md) | [Korean](../ko/cofinal.md)

# Cofinality in both directions

[Main theorems](../../README.md#main-theorems)

For $`X,Y\in\mathcal P`$ and $`M,N\in\mathcal M`$, both statements below hold.

- If $`F(X)\to N`$, there exists $`Y`$ with $`X\to Y`$ and $`F(Y)\to^*N`$.
- If $`E(M)\to Y`$, there exists $`N`$ with $`M\to N`$ and $`E(N)\to^*Y`$.

Thus a point reached in one step after translation can also be reached by taking one step before translation, translating and then taking finitely many further steps.

## Proof

### From terms to matrices

Assume $`F(X)\to N`$ and set $`Z=E(N)`$. By the [bijection](equivalence.md) and [descent](complete.md) we have

```math
F(Z)=N,\qquad Z\lt E(F(X))=X.
```

By cofinality of the fundamental sequence choose $`n`$ with $`Z\leq X[n]`$. For $`Y=X[n]`$ we have $`X\to Y`$.

- If $`Z=Y`$, then $`F(Y)=N`$ and no further steps are needed.
- If $`Z\lt Y`$, then [agreement of reachability](reach.md) gives $`F(Y)\to^+F(Z)=N`$.

### From matrices to terms

Suppose $`E(M)\to Y`$. By [agreement of reachability](reach.md) and $`F(E(M))=M`$ we have $`M\to^+F(Y)`$.
The path has positive length, so we can separate its first step.

```math
M\to N\to^*F(Y).
```

- If $`N=F(Y)`$, then $`E(N)=Y`$.
- If $`N\to^+F(Y)`$, agreement of reachability again gives $`E(N)\to^+E(F(Y))=Y`$.

In either case $`E(N)\to^*Y`$.

## Lean sources

- [Choosing a term from a fundamental sequence](../../lean/Inverse.lean#L562)
- [Cofinality in both directions](../../lean/Inverse/Correspondence.lean#L101)
