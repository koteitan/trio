[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/order.md) | [Chinese (Traditional)](../zh-Hant/order.md) | [English](../en/order.md) | [Japanese](../ja/order.md) | [Korean](../ko/order.md)

# Agreement of orders

[Main theorems](../../README.md#main-theorems)

For $`M,N\in\mathcal M`$ and $`X,Y\in\mathcal P`$ we have

```math
M\lt _{\mathrm{lex}}N\iff E(M)\lt E(N),\qquad
X\lt Y\iff F(X)\lt _{\mathrm{lex}}F(Y).
```

## Proof

### Reaching a lexicographically smaller matrix

Suppose $`M\lt _{\mathrm{lex}}N`$. We use well-founded induction on expansions from $`N`$.

- If $`M=\varnothing`$, then $`N\ne\varnothing`$. Expanding with $`1`$ copy removes the last column. Repeating this finitely many times reaches $`M`$.
- If $`M\ne\varnothing`$, cofinality in the lexicographic order on trio sequences gives an $`n`$ with $`M\leq_{\mathrm{lex}}N[n]`$.
  - If $`M=N[n]`$, one step suffices.
  - If $`M\lt _{\mathrm{lex}}N[n]`$, the induction hypothesis gives $`N[n]\to^+M`$. Prepend $`N\to N[n]`$.

This cofinality property concerns the lexicographic comparison of columns and does not presuppose monotonicity of $`E`$.

### Evaluation preserves order

Applying [descent](complete.md) to each step of the resulting path $`N\to^+M`$ gives $`E(M)\lt E(N)`$.
Conversely, assume $`E(M)\lt E(N)`$. If $`M=N`$ the values coincide, and if $`N\lt _{\mathrm{lex}}M`$ the previous result gives $`E(N)\lt E(M)`$. Both cases are impossible, so trichotomy of the lexicographic order gives $`M\lt _{\mathrm{lex}}N`$.

In particular, $`E(M)=E(N)`$ implies $`M=N`$. We obtained this uniqueness without using $`F`$.
Finally, substitute $`E(F(X))=X`$ and $`E(F(Y))=Y`$ from the [correctness of the search](graph.md) to obtain the statement for translation from terms to matrices.

## Lean sources

- [Constructing a path of expansions from lexicographic order](../../../Ytosk/lean/Ytosk/V3Order.lean#L155)
- [Strict monotonicity and uniqueness of evaluation](../../lean/Inverse.lean#L308)
- [Translation and lexicographic order](../../lean/Inverse/Correspondence.lean#L85)
