[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/equivalence.md) | [Chinese (Traditional)](../zh-Hant/equivalence.md) | [English](../en/equivalence.md) | [Japanese](../ja/equivalence.md) | [Korean](../ko/equivalence.md)

# Translation and evaluation give a bijection

[Main theorems](../../README.md#main-theorems)

The maps $`F:\mathcal P\to\mathcal M`$ and $`E:\mathcal M\to\mathcal P`$ are mutual inverses.

```math
E\circ F=\mathrm{id}_{\mathcal P},\qquad F\circ E=\mathrm{id}_{\mathcal M}.
```

## Proof

The [evaluation theorem](complete.md) uniquely determines $`E(M)\in\mathcal P`$, and the [search theorem](graph.md) uniquely determines $`F(X)\in\mathcal M`$.
Apply the same equivalence $`F(X)=M\iff E(M)=X`$ in two ways.

- Given $`X\in\mathcal P`$, set $`M=F(X)`$. The left side holds, so the right side gives $`E(F(X))=X`$.
- Given $`M\in\mathcal M`$, set $`X=E(M)`$. The right side holds, so the left side gives $`F(E(M))=M`$.

If $`F(X)=F(Y)`$, applying $`E`$ to both sides gives $`X=Y`$. Thus $`F`$ is injective.
Every $`M\in\mathcal M`$ has a preimage $`E(M)`$, so $`F`$ is surjective. The same reasoning applies to $`E`$.

In particular, $`E(\varnothing)=0`$ gives $`F(0)=\varnothing`$.

## Lean sources

- [Bijection](../../lean/Inverse/Correspondence.lean#L57)
- [Both round trips](../../lean/Inverse/Correspondence.lean#L69)
- [Equivalence with an explicit inverse](../../lean/Inverse/Correspondence.lean#L78)
