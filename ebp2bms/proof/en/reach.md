[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/reach.md) | [Chinese (Traditional)](../zh-Hant/reach.md) | [English](../en/reach.md) | [Japanese](../ja/reach.md) | [Korean](../ko/reach.md)

# Agreement of reachability by finitely many expansions

[Main theorems](../../README.md#main-theorems)

Let $`X,Y\in\mathcal P`$ and $`M,N\in\mathcal M`$.

```math
X\to^+Y\iff F(X)\to^+F(Y),\qquad
M\to^+N\iff E(M)\to^+E(N).
```

## Proof

### Reachability of terms

If $`X\to^+Y`$, then $`Y\lt X`$ because every expansion strictly decreases the term.
Conversely, suppose $`Y\lt X`$ and use well-founded induction on $`X`$. By cofinality of the fundamental sequence choose $`n`$ with $`Y\leq X[n]`$.

- If $`Y=X[n]`$, then $`X\to Y`$.
- If $`Y\lt X[n]`$, then $`X[n]\lt X`$, so the induction hypothesis gives $`X[n]\to^+Y`$. Prepend $`X\to X[n]`$.

Thus $`X\to^+Y\iff Y\lt X`$.

### Reachability of matrices

If $`M\to^+N`$, then [descent](complete.md) gives $`E(N)\lt E(M)`$.
Conversely, if $`E(N)\lt E(M)`$, then [agreement of orders](order.md) gives $`N\lt _{\mathrm{lex}}M`$. The path constructed in that proof yields $`M\to^+N`$.

### Comparing the two relations

These results give $`M\to^+N\iff E(N)\lt E(M)\iff E(M)\to^+E(N)`$.
Set $`M=F(X)`$ and $`N=F(Y)`$ and use the [inverse identities](equivalence.md) to obtain the other statement.
The two paths need not have the same length.

## Lean sources

- [Matrix reachability](../../lean/Inverse.lean#L514)
- [Term reachability](../../lean/Inverse.lean#L536)
- [From terms to matrices](../../lean/Inverse/Correspondence.lean#L81)
- [From matrices to terms](../../lean/Inverse/Correspondence.lean#L97)
