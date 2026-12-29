[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/rank.md) | [Chinese (Traditional)](../zh-Hant/rank.md) | [English](../en/rank.md) | [Japanese](../ja/rank.md) | [Korean](../ko/rank.md)

# Expansion rank equals ordinal value

[Main theorems](../../README.md#main-theorems)

For $`X\in\mathcal P`$ and $`M\in\mathcal M`$ we have

```math
\mathrm{rk}_{\mathcal M}(F(X))
=\mathrm{rk}_{\mathcal P}(X)
=\lVert X\rVert,\qquad
\mathrm{rk}_{\mathcal M}(M)=\lVert E(M)\rVert.
```

## Proof

For a well-founded expansion relation, define rank recursively from the ranks of the immediate expansions. For simplicity, write $`r`$ for both rank functions.

- If $`A`$ is terminal, then $`r(A)=0`$.
- Otherwise $`r(A)=\sup\{r(B)+1\mid A\to B\}`$.

Thus $`A\to^+B`$ implies $`r(B)\lt r(A)`$, and $`A\to^*B`$ implies $`r(B)\leq r(A)`$.

By well-founded induction on expansions from $`X`$ we prove $`r(F(X))=r(X)`$.
Assume $`r(F(Y))=r(Y)`$ for every $`X\to Y`$.

### The matrix rank is at most the term rank

Take any $`F(X)\to N`$. By [cofinality](cofinal.md) there exists $`Y`$ with $`X\to Y`$ and $`F(Y)\to^*N`$. Thus

```math
r(N)+1\leq r(F(Y))+1=r(Y)+1\leq r(X).
```

Taking the supremum over all $`N`$ gives $`r(F(X))\leq r(X)`$.

### The term rank is at most the matrix rank

Take any $`X\to Y`$. By [agreement of reachability](reach.md) we have $`F(X)\to^+F(Y)`$. Thus

```math
r(Y)+1=r(F(Y))+1\leq r(F(X)).
```

Taking the supremum over all $`Y`$ gives $`r(X)\leq r(F(X))`$. The two inequalities prove equality of the ranks.

### Agreement with the ordinal denoted by the term

We use two known properties of the construction of countable standard terms. Their order agrees with the order of their ordinal values. Whenever $`\alpha\lt \lVert X\rVert`$, there is a standard term $`Y\lt X`$ satisfying $`\lVert Y\rVert=\alpha`$.

By well-founded induction on expansions from $`X`$ we prove $`r(X)=\lVert X\rVert`$.

- If $`X=0`$, both sides are $`0`$.
- Suppose $`X\ne 0`$.
  - For all $`n`$ we have $`r(X[n])=\lVert X[n]\rVert\lt \lVert X\rVert`$. Taking the supremum of the successor ordinals gives $`r(X)\leq\lVert X\rVert`$.
  - For any $`\alpha\lt \lVert X\rVert`$, choose $`Y\lt X`$ by the property above. By cofinality of the fundamental sequence some $`n`$ satisfies $`Y\leq X[n]`$. Thus $`\alpha=\lVert Y\rVert\leq\lVert X[n]\rVert=r(X[n])\lt r(X)`$. Since this holds for every $`\alpha\lt \lVert X\rVert`$, we have $`\lVert X\rVert\leq r(X)`$.

Finally substitute $`X=E(M)`$ and use $`F(E(M))=M`$.

## Lean sources

- [Matrix expansion conventions and rank](../../lean/Inverse.lean#L232)
- [Rank preservation by two inequalities](../../lean/Inverse.lean#L579)
- [Equality of rank and ordinal value](../../lean/Inverse/Correspondence.lean#L115)
- [Rank and ordinal value for countable standard terms](https://github.com/koteitan/googology-lean/blob/main/Googology/Notation/ExBuchholz/RankVal.lean#L26)
