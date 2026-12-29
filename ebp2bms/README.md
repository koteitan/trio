[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# From extended Buchholz ψ to termination of the Trio Sequence System

[Goals and results](../README.md) · [History of the translation](history.md) · [Main theorems](#main-theorems) · [Correspondence table](sheet/0/README-en.md) · [Examples](python/README.md) · [References](#references)

We use the [`finalOrdinal(true)`](https://github.com/hemisemidemipresent/bms/blob/3a36161111bd835a7dcfbf8321826a79d939387c/src/lib/BMSMatrixAnalysis.js#L170-L179) method of `BMSMatrixAnalysis` in [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms) as the basis for an evaluation map that sends a standard trio sequence $`M`$ below SRO to a countable standard term $`E(M)`$ in the extended Buchholz ψ notation.
We modified the evaluation to [normalize at every step](history.md#timing-of-normalization) and formally proved its correctness in Lean.
We also defined the inverse translation from a countable standard term $`X`$ to a standard trio sequence $`F(X)`$ and proved that [the two maps are mutual inverses](proof/en/equivalence.md).

Here are some examples. The three entries of each column appear in row order.

| $`X`$ | $`F(X)`$ |
|---|---|
| $`0`$ | $`\varnothing`$ |
| $`1`$ | $`(0,0,0)`$ |
| $`2`$ | $`(0,0,0)(0,0,0)`$ |
| $`\omega`$ | $`(0,0,0)(1,0,0)`$ |
| $`\varepsilon_0=\psi_0(\Omega_1)`$ | $`(0,0,0)(1,1,0)`$ |
| $`\psi_0(\Omega_\omega)`$ | $`(0,0,0)(1,1,1)`$ |

Every expansion strictly decreases $`E(M)`$. Moreover, the rank of $`F(X)`$ under expansion is exactly the ordinal denoted by $`X`$.

## Ordinal notation for extended Buchholz ψ

Let $`\mathrm{Ord}`$ denote the class of all ordinals, $`T`$ the set of terms, and $`\mathcal P`$ the set of standard terms below $`\Omega_1`$.

```math
\begin{array}{lrcl}
\text{Collapsing function} & \psi\colon \mathrm{Ord}\times\mathrm{Ord} & \to & \mathrm{Ord} \cr
 & (v,\alpha) & \mapsto & \psi_v(\alpha) \cr
 & & & \cr
\text{Ordinal value} & \lVert\,\cdot\,\rVert\colon T & \to & \mathrm{Ord} \cr
 & X & \mapsto & \lVert X\rVert \cr
 & & & \cr
\text{Domain of the fundamental sequence} & \mathrm{dom}\colon T & \to & T \cr
 & X & \mapsto & \mathrm{dom}(X) \cr
 & & & \cr
\text{Fundamental sequence} & [\,]\colon T\times T & \to & T \cr
 & (X,Y) & \mapsto & X[Y] \cr
 & & & \cr
\text{Expansion at a natural number} & [\,]\colon (\mathcal P\setminus\{0\})\times\mathbb N & \to & \mathcal P \cr
 & (X,n) & \mapsto & X[n]
\end{array}
```

[Definitions of the collapsing function, terms, order, normal forms and fundamental sequences](proof/en/psi.md)

## The Trio Sequence System

Let $`\mathcal T`$ be the set of all trio sequences. To find parents, fix a matrix $`M`$ with $`\ell`$ columns and let $`I_M=\{i\in\mathbb N\mid i\lt \ell\}`$ be its set of column indices.
Write $`\bot`$ for a missing parent. The number $`n`$ of copies in an expansion may be $`0`$.

```math
\begin{array}{lrcl}
\text{Parent} & P_M\colon \{0,1,2\}\times I_M & \to & I_M\cup\{\bot\} \cr
 & (r,i) & \mapsto & P_r(i) \cr
 & & & \cr
\text{Expansion} & [\,]\colon (\mathcal T\setminus\{\varnothing\})\times\mathbb N & \to & \mathcal T \cr
 & (M,n) & \mapsto & M[n]
\end{array}
```

[Definitions of parents, ancestors, expansion and standard trio sequences](proof/en/tss.md)

## The translation

From the set $`\mathcal S`$ of [standard trio sequences](proof/en/tss.md#standard-trio-sequences), remove the endpoint $`S`$ to obtain $`\mathcal M=\mathcal S\setminus\{S\}`$.
Write $`F`$ for translation and $`E`$ for evaluation.

```math
\begin{array}{lrcl}
\text{Translation} & F\colon \mathcal P & \to & \mathcal M \cr
 & X & \mapsto & F(X) \cr
 & & & \cr
\text{Evaluation} & E\colon \mathcal M & \to & \mathcal P \cr
 & M & \mapsto & E(M)
\end{array}
```

[Definitions of translation and evaluation](proof/en/translation.md)

### History

In 2020 Ytosk proposed a method on Fandom for computing an extended Buchholz $`\psi`$-term from a standard trio sequence below SRO.
In 2024 Ytosk developed the definition further in a flowchart on the private Miro board “BMS analysis”. It gives a recursive procedure for finding the subscript and value of each column.
In 2026 hemisemidemipresent published a JavaScript implementation that visualizes these calculations.

Based on that implementation we defined an evaluation map $`E`$ that normalizes terms at each step.
Given a term $`X`$, our translation $`F`$ searches for a matrix $`M`$ satisfying $`E(M)=X`$. We proved that the two maps are mutual inverses.

[History of the definitions and comparison of sources](history.md)

## Proof

Write $`\to`$ for one expansion, $`\to^+`$ for a nonempty finite sequence of expansions and $`\to^*`$ for a finite sequence that may be empty.
Throughout this section, $`X,Y\in\mathcal P`$ and $`M,N\in\mathcal M`$.

### Main theorems

| Theorem and proof | Statement |
|---|---|
| [Descent and cofinality of evaluation](proof/en/complete.md) | If $`M\ne\varnothing`$, then $`E(M[n])\lt E(M)`$. For every $`X\lt E(M)`$, some $`n`$ satisfies $`X\leq E(M[n])`$. |
| [Termination and correctness of the search](proof/en/graph.md) | The search computes $`F(X)`$ in finitely many steps and $`F(X)=M\iff E(M)=X`$. |
| [Bijection](proof/en/equivalence.md) | $`E(F(X))=X`$ and $`F(E(M))=M`$. |
| [Characterization of the image](proof/en/image.md) | Among all three-row matrices, $`F(\mathcal P)=\mathcal S\setminus\{S\}`$. |
| [Agreement of orders](proof/en/order.md) | $`X\lt Y\iff F(X)\lt _{\mathrm{lex}}F(Y)`$. |
| [Reachability by finitely many expansions](proof/en/reach.md) | $`X\to^+Y\iff F(X)\to^+F(Y)`$. |
| [Cofinality in both directions](proof/en/cofinal.md) | If $`F(X)\to N`$, some $`Y`$ satisfies $`X\to Y`$ and $`F(Y)\to^*N`$. The analogous statement holds in the other direction. |
| [Equality of ranks](proof/en/rank.md) | $`\mathrm{rk}(F(X))=\mathrm{rk}(X)=\lVert X\rVert`$. |
| [Counterexamples to preservation of one step and to commutation](proof/en/not_one_step.md) | In either direction a single step can map to more than one step. |
| [Termination for standard trio sequences](proof/en/termination.md) | Even starting at $`S`$, there is no infinite sequence of expansions. |

This last proof uses an established well-foundedness result. The [constructive proof](../README.md#constructive-termination) remains incomplete.

## Lean

### Axioms and prerequisites

The main theorems depend on three axioms, `propext`, `Classical.choice` and `Quot.sound`.
We use the proofs in [googology-lean](https://github.com/koteitan/googology-lean) of well-foundedness for three-row matrices and countable standard terms, cofinality of fundamental sequences and equality of term ranks with ordinal values.
[Descent and cofinality of evaluation](lean/Inverse/Correspondence.lean#L14-L18) have been proved and require no additional hypotheses.

The proofs concern the [evaluation relation with normalization at every step](../Ytosk/lean/Ytosk/Val.lean#L37-L70).
They do not establish equivalence to the minimality condition in [Ytosk's original article](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO) or the correctness of the entire Python program.

### Lean code

[Lean code and list of theorems](lean/README.md)

### Building

Use Lake, which comes with Lean. The file [lean-toolchain](lean/lean-toolchain) specifies Lean `v4.30.0`.

To match the [dependency configuration](lean/lakefile.toml), place [googology-lean](https://github.com/koteitan/googology-lean) next to `trio/` under the name `googology-lean-main/`.
If needed, run the following command from `trio/`.

```sh
git clone https://github.com/koteitan/googology-lean.git ../googology-lean-main
```

From `trio/`, run the following commands to build the [main theorems](lean/Inverse/Correspondence.lean) and their dependencies.

```sh
cd ebp2bms/lean
lake build Inverse.Correspondence
```

To build the whole library, run `lake build` in the same `ebp2bms/lean/` directory.

## Python code

[Using the Python implementation](python/README.md)

## References

### Sources for the definitions and translation

| Author and source | Material used |
|---|---|
| Googology Wiki, [Extended Buchholz's function](https://googology.miraheze.org/wiki/Extended_Buchholz%27s_function) | Denis Maksudov's extension, including the closure $`C_v(\alpha)`$ and collapsing function $`\psi_v(\alpha)`$. |
| P進大好きbot, [Ordinal notation associated with the extended Buchholz OCF](https://googology.fandom.com/ja/wiki/ユーザーブログ:P進大好きbot/拡張Buchholz_OCFに伴う順序数表記), Japanese Googology Wiki, June 9, 2018 | Terms and their order, ordinal values, normal forms, $`\mathrm{dom}(X)`$ and fundamental sequences $`X[Y]`$. |
| BashicuHyudora, [A survey of large numbers in BASIC](https://googology.fandom.com/ja/wiki/ユーザーブログ:BashicuHyudora/BASIC言語による巨大数のまとめ?oldid=15603), Japanese Googology Wiki | Original source of the BM4 expansion rules for the Bashicu Matrix System. |
| Koteitan, [Mathematical definition of Bashicu matrices](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義), Japanese Googology Wiki, September 22, 2018 | Parents, intervals to copy, increments and the ascending matrix. We use the three-row case for trio sequence expansion. |
| Ytosk, [Algorithm that changes BMS matrices into ordinals up to SRO](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO), Googology Wiki, September 6, 2020 | The endpoint $`S`$ and the evaluation of matrices from column subscripts and values. |
| Ytosk, flowchart on the private Miro board “BMS analysis”, June 3, 2024 | Recursive procedures for finding the upgrade target, subscript and value of each column. |
| [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms), [May 19, 2026 revision](https://github.com/hemisemidemipresent/bms/tree/3a36161111bd835a7dcfbf8321826a79d939387c) | JavaScript implementation underlying $`E`$. The method `finalOrdinal(true)` adds the values of zero columns in order and normalizes the sum at the end. |

### Papers and lecture notes used in the proofs

- W. Buchholz, [A new system of proof-theoretic ordinal functions](https://epub.ub.uni-muenchen.de/3841/), *Annals of Pure and Applied Logic* **32** (1986), 195–207. We used Lemmas 3.2–3.6 in Section 3 to show that fundamental sequences yield standard terms. In the extended system we also check the components of the subscript itself.
- T. Arai, [Wellfoundedness proof with the maximal distinguished set](https://arxiv.org/abs/2211.08619), 2022. We used the method of proving well-foundedness of standard terms via the maximal distinguished set.
- T. Arai, [Lectures on Ordinal Analysis](https://arxiv.org/abs/2304.00246), 2023. We applied the closure and induction arguments from Section 3 to extended Buchholz terms. The [well-foundedness proof](../Ytosk/wf.md) lists the corresponding lemmas.
- T. J. Carlson, [Elementary patterns of resemblance](https://www.sciencedirect.com/science/article/pii/S0168007200000403), *Annals of Pure and Applied Logic* **108** (2001), 19–77. This work underlies the relation on ordinals assigned to columns in the matrix well-foundedness proof used here.

### Formalizations and implementations

- [koteitan/bms-elem-pattern](https://github.com/koteitan/bms-elem-pattern) proves termination of the Bashicu Matrix System using Carlson's elementary substructure relation. See also the [three-row case](https://github.com/koteitan/bms-elem-pattern/blob/main/proof/tss/README.md).
- From [koteitan/googology-lean](https://github.com/koteitan/googology-lean) we use the results on [fundamental sequences, cofinality and ranks of countable standard terms](https://github.com/koteitan/googology-lean/blob/main/Googology/Notation/ExBuchholz/README-ja.md) and the [extension of the termination proof to arbitrary matrices](https://github.com/koteitan/googology-lean/blob/main/Googology/Notation/BMS/Any.lean).
- [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms) is the JavaScript implementation we consulted for the recursive calculation of Ytosk's evaluation.
