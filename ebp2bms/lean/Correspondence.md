[← Back](../README.md) | [Chinese (Simplified)](Correspondence-zh-Hans.md) | [Chinese (Traditional)](Correspondence-zh-Hant.md) | [English](Correspondence.md) | [Japanese](Correspondence-ja.md) | [Korean](Correspondence-ko.md)

# Ytosk evaluation and the full correspondence for standard trio sequences

[Correspondence.lean](Inverse/Correspondence.lean) collects the two conversions and their proofs.
The [earlier account](README.md) assumed `Desc3` and `EvalCof`.
The theorems `Correspondence.descent` and `Correspondence.evalCof` now prove them, respectively.

## Objects in the correspondence

- Terms are instances of `Term.exbOT.State` from googology-lean. They comprise all standard terms below $`\Omega_1`$, including $`0`$.
- Matrices are instances of [trio.State](Inverse.lean#L146). These are all standard three-row matrices satisfying Ytosk's `Std` except the endpoint `SRO`. The empty matrix is included.

`toTrio a` returns the matrix corresponding to term $`a`$. Ytosk's evaluation relation `Val` defines this correspondence.
Conversely, `toPsi M` evaluates matrix $`M`$ and transfers the syntax of the term to googology-lean.

```lean
toTrio a = M ↔ Ytosk.Val M.1 (readTerm a.1)
```

The theorem `graph` expresses this equivalence, and `equivalence` gives a bijection.
When `toAll` embeds the result into the system of all three-row matrices, its image still consists exactly of the standard matrices above. This is the statement of `image`.

## Using Lean

Arrange the dependencies as in the [build instructions](../README.md#building) and run the following from the repository root.

```sh
cd ebp2bms/lean
lake build Inverse.Correspondence
```

```lean
import Inverse.Correspondence
open Ytosk.Inverse Ytosk.Inverse.Correspondence

#eval (toTrio (Witness.num 3)).1
#eval (toTrio Witness.low).1
#eval (toTrio Witness.high).1
#eval (toPsi Witness.highM).1 == Witness.high.1

#check equivalence
#check matrix_rank
#print axioms rank
#print axioms cofinal
```

The first three examples are $`3,\omega,\psi_0(\Omega_\omega)`$, yielding the matrices below in order. The last check returns `true`.

```text
(000)(000)(000)
(000)(100)
(000)(111)
```

`toTrio` increases the bound for [search](Inverse.lean#L942) starting at 1.
Some finite bound must succeed, and each failure reduces the minimum number of remaining attempts before success.
This measure is used only to prove termination. Large terms can take a long time to compute.
The [Python version](../inverse.py) also uses prefixes and runs a different algorithm. This termination proof concerns the Lean version.

## Proved properties

| Property | Terms to matrices | Matrices to terms |
|---|---|---|
| Round trip gives the identity | `toPsi_toTrio` | `toTrio_toPsi` |
| Term order agrees with matrix lexicographic order | `order` | `order` and the round trip |
| Reachability by a positive finite number of expansions agrees | `reach` | `reverse_reach` |
| Cofinality | `cofinal` | `reverse_cofinal` |
| Rank equals the ordinal denoted by the term | `rank_eq_val` | `matrix_rank` |
| Counterexample to single-step preservation | `not_one_step` | `reverse_not_one_step` |
| `TransGoals` from googology-lean | `standardGoals` | `reverseGoals` |

Suppose one expansion of the image of a term $`a`$ gives $`N`$. The theorem `cofinal` lets us choose a one-step expansion $`b`$ of $`a`$
whose image reaches $`N`$ in zero or more steps. See also the [explanation of rank](../../rank.md).

There are counterexamples to single-step preservation in both directions. Although $`\psi_0(\Omega_\omega)[0]=\omega`$, the corresponding matrices require at least two steps.
Conversely, expanding $`(000)(111)`$ with zero copies gives the empty matrix, but no single expansion of $`\psi_0(\Omega_\omega)`$ gives $`0`$.
Thus no reindexing can make either conversion commute with expansion.

## The final induction

[Forest.Complete](Inverse/Forest.lean#L459) asserts that a surjection reversing the evaluation relation exists and preserves rank for every term.
This follows from the [reduction to the final comparison](Inverse/VaultReturnLayerConflict.lean) and
[layered_descent](Inverse/VaultReturnLayerDescent.lean).

1. Assume a counterexample and restrict to the [branch containing the first differing column](Inverse/VaultReturnLayerEdge.lean).
2. [Start the comparison](Inverse/VaultReturnLayerStart.lean) and choose the last node satisfying the conditions.
3. Use [Core.win](Inverse/VaultReturnLayerBump.lean) to show that the sequence of child values on the left is lexicographically larger at this node.
   Otherwise tracking changes in the [output](Inverse/VaultReturnLayerPair.lean) or [subscript](Inverse/VaultReturnLayerWeight.lean) produces a later node.
4. From this node [reconstruct the comparison conditions for every shorter prefix](Inverse/VaultReturnLayerInner.lean).
   This gives the same counterexample with a smaller rank of the evaluation call, contradicting the induction hypothesis.

The decreasing rank here is a natural number assigned to an evaluation call inside the matrix.
The left side of `matrix_rank` is the ordinal rank under expansion of the entire matrix.

The forward implication of [rank_inverse_iff](Inverse.lean#L779) yields descent and cofinality from `Complete`.
For the public theorems `#print axioms` reports three axioms, `propext`, `Classical.choice` and `Quot.sound`.
