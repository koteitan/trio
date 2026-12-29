[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/graph.md) | [Chinese (Traditional)](../zh-Hant/graph.md) | [English](../en/graph.md) | [Japanese](../ja/graph.md) | [Korean](../ko/graph.md)

# Termination and correctness of the search

[Main theorems](../../README.md#main-theorems)

For every $`X\in\mathcal P`$ the [search](translation.md#translating-terms-into-trio-sequences) succeeds in finitely many steps. Moreover, for $`M\in\mathcal M`$ we have

```math
F(X)=M\iff E(M)=X.
```

## Proof

### The first expansion can exceed the target

Set $`A_0=1`$ and $`A_{r+1}=\psi_{A_r}(0)`$. The matrix $`S[n+1]`$ consists of a zero column followed by $`n+1`$ copies of $`(1,1,1)(2,1,1)(3,1,0)`$.
Number the triples of columns by $`j`$, with column indices $`3j-2,3j-1,3j`$ for $`1\leq j\leq n+1`$.
Evaluate the columns from right to left.

- No column upgrades the subscript of the last column, so $`v_{3(n+1)}=1=A_0`$.
- For $`j\lt n+1`$ we have $`U(3j)=3j+1`$. The subscript of the first column of the next triple is a single principal term, so $`v_{3j}=L(v_{3j+1})=v_{3j+1}`$.
- Suppose $`v_{3j}=A_r`$ in triple $`j`$. Column $`3j`$ has no children, so $`o_{3j}=\psi_{A_r}(0)=A_{r+1}`$. This value is a fixed point of exponentiation with base $`\omega`$. The middle column equals $`B_{3j-2}`$ and its only child is column $`3j`$, giving $`v_{3j-2}=W(\Sigma(1,W(A_{r+1})))=A_{r+1}`$. The middle column drops out of the sum over children, yielding $`o_{3j-2}=A_{r+2}`$.

This gives $`v_{3j}=A_{n+1-j}`$. Starting with triple $`2`$, each first column upgrades the subscript of the previous triple's last column and has a last child of the special form. Only the first column of triple $`1`$ contributes to the sum over children of the zero column. Hence

```math
E(S[n+1])=\psi_0(A_{n+2}).
```

By structural induction on finite terms, for every $`B`$ we can find $`n`$ with $`B\lt A_{n+2}`$.

- If $`B=0`$, take $`n=0`$.
- If $`B=\psi_C(D)+R`$, the induction hypothesis gives $`n`$ such that $`C\lt A_{n+2}`$. Comparing leading subscripts gives $`B\lt \psi_{A_{n+2}}(0)=A_{n+3}`$.

If $`X=0`$, then $`E(S[1])\gt X`$. If $`0\lt X\lt \Omega_1`$, the leading subscript is $`0`$, so write $`X=\psi_0(B)+R`$. With $`n`$ as above, comparison of arguments gives $`X\lt E(S[n+1])`$.

### The search can always continue

Consider $`M\in\mathcal M`$ with $`X\leq E(M)`$.

- If $`X=E(M)`$, return $`M`$.
- If $`X\lt E(M)`$, then $`M\ne\varnothing`$. By [cofinality of evaluation](complete.md) some $`i`$ satisfies $`X\leq E(M[i])`$. Taking the least such index $`j`$ gives $`X\leq E(M[j])\lt E(M)`$.

In the latter case each replacement of the matrix by $`M[j]`$ strictly decreases its standard term. Well-foundedness of standard terms ensures termination after finitely many replacements. The initial expansion likewise admits a least suitable index, so the search from $`S`$ reaches the target.

### A finite bound reproduces the same path

Let $`M_0=S,\ldots,M_d`$ be the path chosen without a bound, where $`M_{r+1}=M_r[j_r]`$ and $`E(M_d)=X`$. Set

```math
k=\max\bigl(\{d+1\}\cup\{r+j_r+1\mid 0\leq r\lt d\}\bigr)
```

At stage $`r`$ the remaining bound satisfies $`k-r\gt j_r`$. We can therefore check every index up to $`j_r`$, and no earlier one works. At the end $`k-d\geq1`$ still allows the equality test. Thus $`F_k(X,S)=M_d`$.
Increasing the bound preserves the path. Consequently there is a least successful bound $`k_X`$.

### Correctness

On success the search has reached $`M_d\ne S`$ from $`S`$ by expansion and checked $`E(M_d)=X`$. Hence $`E(F(X))=X`$.
Conversely, $`E(M)=X`$ gives $`E(M)=E(F(X))`$, so [strict monotonicity of evaluation](order.md) gives $`M=F(X)`$.

## Lean sources

- [Evaluating a matrix of repeated triples](../../../Ytosk/lean/Ytosk/V3BaseV.lean#L140)
- [Expansion from the endpoint and an upper bound](../../lean/Inverse.lean#L115)
- [Bounded search](../../lean/Inverse.lean#L931)
- [Existence of a successful bound](../../lean/Inverse.lean#L1014)
- [Search with increasing bounds and its termination](../../lean/Inverse/Correspondence.lean#L20)
- [Correctness of translation](../../lean/Inverse/Correspondence.lean#L53)
