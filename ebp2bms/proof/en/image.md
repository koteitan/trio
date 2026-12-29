[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/image.md) | [Chinese (Traditional)](../zh-Hant/image.md) | [English](../en/image.md) | [Japanese](../ja/image.md) | [Korean](../ko/image.md)

# Characterization of the image among all three-row matrices

[Main theorems](../../README.md#main-theorems)

Let $`\mathcal A=\bigcup_{\ell\geq 0}(\mathbb N^3)^\ell`$ be the set of all three-row matrices.
Viewing the values of $`F`$ as elements of $`\mathcal A`$, we have

```math
M\in F(\mathcal P)\iff M\in\mathcal S\ \land\ M\ne S.
```

## Proof

### Necessity

Let $`M=F(X)`$. The search starts at $`S`$ and replaces the current matrix with an expansion at each step. By the [definition of standard trio sequences](tss.md#standard-trio-sequences), each candidate belongs to $`\mathcal S`$.
The search never returns $`S`$ itself, so $`M\in\mathcal S\setminus\{S\}`$.

### Sufficiency

Suppose $`M\in\mathcal S`$ and $`M\ne S`$. Then $`M\in\mathcal M`$, so $`X=E(M)`$ is a countable standard term.
The [bijection](equivalence.md) gives $`F(X)=F(E(M))=M`$.

### Why exclude the endpoint?

The subscripts and column values at $`S`$ have a circular dependency. Number the columns from $`0`$.

- Since $`C_2=B_1`$, computing $`v_1`$ uses the value $`o_3`$ of the child of column $`2`$.
- Computing $`o_3`$ uses $`v_3`$.
- Since $`P_1(3)=0`$ and $`U(3)=1`$, computing $`v_3`$ uses $`v_1`$.

A numbering of the dependencies would therefore require $`h(v_1)\gt h(o_3)\gt h(v_3)\gt h(v_1)`$, a contradiction.
Hence $`S`$ itself admits no evaluation.

## Lean sources

- [Nonexistence of an evaluation at the endpoint](../../../Ytosk/lean/Ytosk/Val.lean#L189)
- [Embedding into three-row matrices and its image](../../lean/Inverse.lean#L1109)
- [Characterization of the image](../../lean/Inverse/Correspondence.lean#L182)
