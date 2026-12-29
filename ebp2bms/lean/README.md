[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# Lean code for the translation

[Translation](../README.md) · [Mathematical proofs](../README.md#main-theorems) · [Proof structure and examples](Correspondence.md) · [Python implementation](../python/README.md)

Start with [Inverse/Correspondence.lean](Inverse/Correspondence.lean) in the namespace `Ytosk.Inverse.Correspondence`.
Use `toTrio` to convert countable standard terms into standard trio sequences and `toPsi` for the reverse direction.

```lean
import Inverse.Correspondence
open Ytosk.Inverse Ytosk.Inverse.Correspondence

#eval (toTrio (Witness.num 3)).1
#eval (toTrio Witness.low).1
#eval (toTrio Witness.high).1
#eval (toPsi Witness.highM).1 == Witness.high.1

#check graph
#check equivalence
#check matrix_rank
#print axioms Ytosk.Inverse.Correspondence.complete
#print axioms rank_eq_val
```

This computes the images of $`3`$, $`\omega`$ and $`\psi_0(\Omega_\omega)`$ in order, then checks the inverse.

```text
(000)(000)(000)
(000)(100)
(000)(111)
true
```

## Guide to the files

| File | Purpose |
|---|---|
| [Inverse/Correspondence.lean](Inverse/Correspondence.lean#L14) | Public conversion functions and main theorems without extra hypotheses |
| [Inverse.lean](Inverse.lean#L35) | Conversion between term representations, expansion systems, evaluation, search and individual checks |
| [Ytosk/Val.lean](../../Ytosk/lean/Ytosk/Val.lean#L37) | `Ytosk.Val` combines column evaluation formulas and their dependencies |
| [Ytosk/Term.lean](../../Ytosk/lean/Ytosk/Term.lean) · [OT.lean](../../Ytosk/lean/Ytosk/OT.lean) | Term operations, normalization and normal form checks |
| [Ytosk/BMS.lean](../../Ytosk/lean/Ytosk/BMS.lean#L24) · [Eval.lean](../../Ytosk/lean/Ytosk/Eval.lean#L45) | Matrix expansion and parent computation |
| [Inverse/Forest.lean](Inverse/Forest.lean#L459) | Collects the results needed for the entire domain in `Forest.Complete` |
| [Inverse/VaultReturnLayerDescent.lean](Inverse/VaultReturnLayerDescent.lean#L14) | Final induction and `full_correspondence` |

In the [earlier interface](Inverse.lean#L610), `goals` and `goalsAll` take `Desc3` and `EvalCof` as arguments.
Both properties now follow from [descent and evalCof](Inverse/Correspondence.lean#L17-L18).
Specifically, apply the forward implication of [rank_inverse_iff](Inverse.lean#L779) to `full_correspondence`.
See [terminates_of_desc3](../../Ytosk/lean/Ytosk/V3Top.lean#L611) for the reduction to termination including the endpoint.

## Main theorems

| Mathematical account | Declarations |
|---|---|
| [Descent and cofinality of evaluation](../proof/en/complete.md) | [descent, evalCof](Inverse/Correspondence.lean#L17) |
| [Termination and correctness of search](../proof/en/graph.md) | [run, toTrio, graph](Inverse/Correspondence.lean#L35) |
| [Bijection](../proof/en/equivalence.md) | [bijective, toPsi, toPsi_toTrio, toTrio_toPsi, equivalence](Inverse/Correspondence.lean#L57) |
| [Image](../proof/en/image.md) | [image](Inverse/Correspondence.lean#L182) |
| [Order](../proof/en/order.md) | [order](Inverse/Correspondence.lean#L85) |
| [Reachability](../proof/en/reach.md) | [reach, reverse_reach](Inverse/Correspondence.lean#L81) |
| [Cofinality in both directions](../proof/en/cofinal.md) | [cofinal, reverse_cofinal](Inverse/Correspondence.lean#L101) |
| [Rank](../proof/en/rank.md) | [rank, rank_eq_val, matrix_rank](Inverse/Correspondence.lean#L115) |
| [One-step counterexamples](../proof/en/not_one_step.md) | [not_one_step, reverse_not_one_step](Inverse/Correspondence.lean#L127) |

## Seven goals from googology-lean

The results for [TransGoals](https://github.com/koteitan/googology-lean/blob/main/Googology/Goals/Basic.lean) are collected in
[standardGoals](Inverse/Correspondence.lean#L150), [reverseGoals](Inverse/Correspondence.lean#L156) and [allGoals](Inverse/Correspondence.lean#L187).

| Goal | Countable standard terms to standard matrices | Standard matrices to countable standard terms | Countable standard terms to all three-row matrices |
|---|---|---|---|
| Map | `toTrio` | `toPsi` | `toAll` |
| One-step preservation | Counterexample | Counterexample | Counterexample |
| Commutation with expansion | Counterexample | Counterexample | Counterexample |
| Injectivity | Proved | Proved | Proved |
| Surjectivity | Proved | Proved | Endpoint has no preimage |
| Cofinality | Proved | Proved | Proved |
| Rank preservation | Proved | Proved | Proved |

## Connections to other formalizations

- [read_lt and read_ot](Inverse.lean#L51) compare term order and standardness in `googology-lean` and `Ytosk`.
- [bm4_wf and bm4_rank](Inverse.lean#L227) use matrix well-foundedness and rank from `googology-lean`.
  A copy count of $`n+1`$ corresponds to index $`n`$ in `bmsAllL 2`. Repeatedly deleting the final column reaches the prefix given by $`0`$ copies.
- [Witness](Inverse.lean#L386) handles the two matrices used in the counterexamples. The [natural number examples](Inverse.lean#L684) use matrices of zero columns.
- [search](Inverse.lean#L931) is a bounded search. See `search_sound` for correctness on success, `search_injective` for injectivity, `searchFrom_mono` for preservation of success under larger bounds and `search_total` for the existence of a successful bound.

## Building and checking individual conversions

Follow the [build instructions](../README.md#building) to build the main theorems.
To check a conversion, run the [proof generator](../python/certificate.py) in `trio/` and check the generated file with Lean.

```sh
python3 -m ebp2bms.python.certificate 'psi(W_w)' > /tmp/YtoskExample.lean
cd ebp2bms/lean
lake env lean /tmp/YtoskExample.lean
```

[evaluate_val](Inverse.lean#L882) guarantees that evaluation takes at most $`2`$ times the number of columns in iterations.
[checkTrace_iff](Inverse.lean#L901) also shows that each correct pair admits an expansion trace that passes the check.
These checks cover individual expansion steps, standardness and values. They do not cover termination of the entire Python search or string parsing.
Large expressions can hit computation limits. Verify that the check exits with code `0`.
