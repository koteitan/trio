[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/termination.md) | [Chinese (Traditional)](../zh-Hant/termination.md) | [English](../en/termination.md) | [Japanese](../ja/termination.md) | [Korean](../ko/termination.md)

# Termination for standard trio sequences

[Main theorems](../../README.md#main-theorems)

Let $`M_0\in\mathcal S`$. At each step choose any natural number $`n_i`$ and set $`M_{i+1}=M_i[n_i]`$. Stop when the empty matrix appears.
The process terminates after finitely many steps for every choice of $`n_i`$.

## Proof

First we verify that no expansion returns to the endpoint $`S`$.

- If $`M=S`$, the number of columns of $`S[n]`$ is $`1+3n`$. The endpoint $`S`$ has $`5`$ columns, and no natural number $`n`$ satisfies $`1+3n=5`$.
- If $`M\in\mathcal M`$ and $`M\ne\varnothing`$, then [descent](complete.md) ensures that $`M[n]`$ has an evaluation. Since [the endpoint has no evaluation](image.md), $`M[n]\ne S`$.

Suppose expansions continue indefinitely. Even if $`M_0=S`$, every matrix from $`M_1`$ onward belongs to $`\mathcal M`$ and is nonempty. Consequently

```math
E(M_1)\gt E(M_2)\gt E(M_3)\gt \cdots
```

is an infinite descending sequence of countable standard terms. This contradicts well-foundedness of their order, so expansion terminates after finitely many steps.
Every nonempty matrix has an expansion. Hence the final matrix is $`\varnothing`$.

### Assumptions used here

The proof of [descent of evaluation](complete.md) already uses well-foundedness of expansion for three-row matrices to justify induction.
Thus we have proved that descent implies termination and applied that implication to standard matrices.
The [original goal](../../../README.md#constructive-termination) of deriving termination constructively without first using matrix well-foundedness remains open.

## Lean sources

- [Importing well-foundedness for matrices](../../lean/Inverse.lean#L211)
- [Well-foundedness of standard terms](../../../Ytosk/lean/Ytosk/WF.lean#L272)
- [Descent of evaluation](../../lean/Inverse/Correspondence.lean#L17)
- [Reduction to termination including the endpoint](../../../Ytosk/lean/Ytosk/V3Top.lean#L611)
