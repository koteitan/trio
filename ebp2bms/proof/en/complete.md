[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/complete.md) | [Chinese (Traditional)](../zh-Hant/complete.md) | [English](../en/complete.md) | [Japanese](../ja/complete.md) | [Korean](../ko/complete.md)

# Descent and cofinality of evaluation

[Main theorems](../../README.md#main-theorems)

Let $`M\in\mathcal M`$. Then $`E(M)`$ is a uniquely determined countable standard term. If $`M\ne\varnothing`$, both statements below hold.

- For every $`n\in\mathbb N`$, $`E(M[n])\lt E(M)`$.
- If $`X\in\mathcal P`$ and $`X\lt E(M)`$, then for some $`n\in\mathbb N`$ we have $`X\leq E(M[n])`$.

## Proof

### Existence and uniqueness of evaluation

For a matrix of $`\ell`$ columns, we need the $`2\ell`$ values $`v_0,o_0,\ldots,v_{\ell-1},o_{\ell-1}`$.
Write $`u\succ w`$ if the expression for $`u`$ refers to $`w`$.
In the formulas for [column subscripts and values](translation.md#column-subscripts-and-values), count only dependencies used in the actual calculation.

We use a lemma about dependencies in standard matrices. For a matrix reached by one or more expansions from $`S`$ there exists a numbering $`h`$ by natural numbers such that $`u\succ w`$ implies $`h(u)\gt h(w)`$. We prove this by induction on the number of expansions from $`S`$.

- At the first expansion $`S[n]`$ we have $`\ell=1+3n`$. Apart from the subscript of the zero column, any reference to another column points to a column on the right or to the subscript of the zero column. Use the following numbering.
  - $`h(v_0)=0`$.
  - For $`0\lt i\lt \ell`$, set $`h(v_i)=2(\ell-i)`$.
  - For $`0\leq i\lt \ell`$, set $`h(o_i)=2(\ell-i)+1`$.
- If the expansion is a prefix, restrict the numbering to the remaining columns. This covers dropping a final zero column and using copy counts $`0,1`$.
- With at least $`2`$ copies, extend the numbering according to the expansion row $`t`$. For $`t=0`$ put the copies in sequence. For $`t=1`$ use induction on the number of copies. For $`t=2`$ preserve the inequalities between numbers even for references to grandchildren's values in the subscript formula.

Computing in increasing order of $`h`$ determines all values. If two assignments disagree, choose a disagreement with minimal $`h`$. The assignments agree on all values referenced there and substitute them into the same formula, a contradiction.
Replacing $`h(u)`$ with $`\#\{w\mid h(w)\lt h(u)\}`$ also makes all numbers less than $`2\ell`$.

### Auxiliary sequences for comparison with matrices

Write $`X[k]`$ for the [fundamental sequence in the main theorems](psi.md#fundamental-sequences) and $`X\langle k\rangle`$ for the auxiliary sequence used to compare with matrix values.
The latter starts diagonalization at $`0`$. For standard terms and admissible indices the recursion is as follows.

- If $`X=\psi_A(B)`$, $`d(B)=\Omega_{\mu+1}`$ and $`A\leq\mu`$, use the following clauses.
  - $`\gamma_0=0`$.
  - $`\gamma_{k+1}=\psi_\mu(B\langle\gamma_k\rangle)`$.
  - $`X\langle k\rangle=\psi_A(B\langle\gamma_k\rangle)`$.
- In all other cases use the fundamental sequence rules with the auxiliary sequence also used for recursive expansions on the right.

For example, when $`X=\varepsilon_0=\psi_0(\Omega_1)`$ we have $`\Omega_1[Y]=Y`$, so

```math
X[0]=\psi_0(\psi_0(0))=\omega,\qquad
X\langle 0\rangle=\psi_0(0)=1.
```

We need only that the auxiliary sequence is cofinal below $`X`$. We do not use agreement at equal indices.

### Comparison lemma for expansions

For $`M\in\mathcal M\setminus\{\varnothing\}`$ the matrix comparison lemma gives $`E(M)\in\mathcal P`$ and the following two-sided bound.

```math
\forall k\in\mathbb N\ \exists n\geq k+2,\qquad
E(M)\langle k\rangle\leq E(M[n])\lt E(M).
\tag{1}
```

It suffices to choose one expansion for each $`k`$. The main difficulty is that appending a column can change subscripts of existing columns. We outline the induction for this comparison.

#### Sums separated by zero columns

Call a column a root when its entry in row $`0`$ is $`0`$. In a standard matrix such a column is a zero column. Let $`A`$ be the initial segment containing only the first root and $`B`$ the remainder starting at the next root. We also prove that the root values are standard principal terms in nonincreasing order.

- If $`B=\varnothing`$, the root value $`o_0`$ equals the matrix value.
- If $`B\ne\varnothing`$, then $`B`$ starts with a zero column, so parent searches in $`B`$ cannot cross its left boundary. Nor can the zero column upgrade a subscript to its left. Hence
  - $`(A\mathbin{\frown}B)[n]=A\mathbin{\frown}B[n]`$.
  - $`E(A\mathbin{\frown}B)=E(A)+E(B)`$. Since the principal terms on the right are nonincreasing, addition erases no principal term from the left summand.

Set $`Q=E(A)`$. Descent for $`B`$ gives $`Q+E(B[n])\lt Q+E(B)`$.
Cofinality for $`X\lt Q+E(B)`$ also splits into two cases.

- If $`X\leq Q`$, then $`X\leq Q+E(B[n])`$ for every $`n`$.
- If $`Q\lt X`$, the lexicographic order of principal terms lets us write $`X=Q+Y`$ with $`Y\lt E(B)`$. By cofinality for $`B`$ choose $`n`$ such that $`Y\leq E(B[n])`$.

Expansion of a matrix with one root can create multiple roots when $`p=t=0`$. All increments then equal $`0`$, so the segment excluding the last column repeats unchanged. Initially the principal terms are equal. While only the part on the right expands, its leading principal term never exceeds $`Q`$. Thus the sum argument applies repeatedly.

#### Comparison for a single root

Up to $`(0,0,0)(1,1,1)(1,1,0)`$ we use a comparison lemma for the initial segment. For larger matrices the induction compares sequences of children as follows.

Compare a prefix of length $`p`$ with its extension by one column. Among existing children counted in both sums, only the last child counted in the prefix can increase in value. If a counted child farther right remains, the segment up to that child already determines the values to its left.

Denote the two sequences of child values by $`L,R`$ and their common initial segment by $`P`$. If $`L`$ is lexicographically larger, there are two cases.

- If $`R`$ is a proper prefix of $`L`$, only the left side has remaining principal terms.
- Otherwise write $`L=P\mathbin{\frown}(\psi_U(V))\mathbin{\frown}L'`$ and $`R=P\mathbin{\frown}(R_0)\mathbin{\frown}R'`$ with $`R_0\lt \psi_U(V)`$.

In the second case examine the effect of [normalization](translation.md#normalization) on the comparison. Let $`A`$ be the outer subscript and $`B`$ the argument obtained after processing $`P`$. Immediately after the first differing principal term on the left, the argument $`B'`$ is as follows.

- If $`B\lt V`$ and $`\Omega_A\lt \psi_U(V)`$, set $`D=K_{U\oplus1}(V)`$. Then $`B'=D\oplus(\psi_U(V)\ominus\psi_U(D))`$.
- Otherwise $`B'=B\oplus\psi_U(V)`$.

Suppose both sequences consist of nonincreasing standard principal terms. For the left argument after normalization to be at most the right one, the right sequence must contain a principal term $`\psi_W(Z)`$ at or after $`R_0`$ satisfying

```math
A\leq W\lt U,\qquad B'\leq Z.
```

Thus comparing only the first difference is insufficient. We must track principal terms on the right with small subscripts but large arguments.

#### Induction reducing the comparison to smaller dependency numbers

Let $`x,y`$ be the starting positions of the two segments and $`u`$ the length before their first difference. For $`0\leq q\lt u`$ define the row differences between corresponding columns by $`\delta_r(q)=a_{r,y+q}-a_{r,x+q}`$. The comparison conditions include the following.

- $`\delta_0(q)=\delta_0(0)`$, $`\delta_2(q)=0`$ and $`\delta_1(q)\geq0`$.
- If $`x+i\preceq_0 x+j`$ and $`j\lt u`$, then $`\delta_1(j)\leq\delta_1(i)`$.
- If $`x+i\preceq_1 x+j`$ and $`j\lt u`$, then $`\delta_1(j)=\delta_1(i)`$.

On the branch leading to the difference, take the last position $`z\lt u`$ where row $`2`$ is $`0`$ on both sides and the child correspondence and bounds on subscripts hold. If the left sequence of child values there were not lexicographically larger, following the next child or a grandchild that raises the subscript would give a position farther right satisfying the same conditions. This contradicts maximality of $`z`$.

Use this comparison to shift the starting positions to $`(x+z,y+z)`$. A new prefix of length $`q\leq u-z`$ corresponds to the suffix of the original prefix of length $`z+q`$. Indeed the new differences satisfy $`\delta'_r(i)=\delta_r(z+i)`$, so restriction preserves the preceding equalities and inequalities. The lemmas on child correspondence and bounds for shorter prefixes recover the comparison conditions.

The new comparison follows dependencies of the original evaluation, so its number under $`h`$ is strictly smaller. Applying this to a counterexample of least number gives a contradiction.
We use induction on matrix length for proper prefixes and induction on dependency numbers within a single matrix. We now derive two conclusions from the comparison lemma.

### Descent for every copy count

Using the established well-foundedness of expansion on standard matrices, assume descent holds for all matrices reached from $`M`$ by one or more expansions.
If $`i\leq n`$, then $`M[i]`$ is a prefix of $`M[n]`$. Expanding with $`1`$ copy deletes one final column at a time, so $`M[n]\to^* M[i]`$.

Choose any $`i`$. Use $`(1)`$ with $`k=i`$ to choose $`n`$. Applying the induction hypothesis along the path from $`M[n]`$ gives

```math
E(M[i])\leq E(M[n])\lt E(M).
```

The first inequality allows $`M[i]=M[n]`$.

### Cofinality

Suppose $`X\lt E(M)`$. The properties of the auxiliary sequence give $`k`$ with $`X\leq E(M)\langle k\rangle`$.

- If $`E(M)`$ is a successor term, its predecessor is at least $`X`$, so $`k=0`$ suffices.
- If $`E(M)`$ is a limit term, use cofinality of the auxiliary sequence.

For this $`k`$ take $`n`$ from $`(1)`$ to get $`X\leq E(M)\langle k\rangle\leq E(M[n])`$.
For the empty matrix we have $`E(\varnothing)=0`$.

## Lean sources

- [Existence of evaluation](../../../Ytosk/lean/Ytosk/V3Total.lean#L57)
- [Uniqueness of the value](../../../Ytosk/lean/Ytosk/Val.lean#L176)
- [Compressing numbers and counting evaluation steps](../../lean/Inverse.lean#L850)
- [Definition of the auxiliary sequence](../../../Ytosk/lean/Ytosk/FS.lean#L59)
- [Cofinality of the auxiliary sequence](../../../Ytosk/lean/Ytosk/WfCof.lean#L68)
- [Evaluating a sum split at a zero column](../../lean/Inverse/Stack.lean#L52)
- [Descent and cofinality for sums](../../lean/Inverse/Stack.lean#L113)
- [Creating multiple roots from one](../../lean/Inverse/Forest.lean#L126)
- [Root decomposition and induction](../../lean/Inverse/Forest.lean#L425)
- [Last child in a prefix](../../lean/Inverse/VaultReturnTree.lean#L21)
- [Comparison before and after normalization](../../lean/Inverse/VaultReturnLevelStep.lean#L36)
- [Row differences of corresponding columns](../../lean/Inverse/VaultReturnLayer.lean#L14)
- [Restriction to a subsequence](../../lean/Inverse/VaultReturnLayerGap.lean#L70)
- [Comparison at the last position](../../lean/Inverse/VaultReturnLayerBump.lean#L168)
- [Restriction to a shorter prefix](../../lean/Inverse/VaultReturnLayerInner.lean#L242)
- [Final induction](../../lean/Inverse/VaultReturnLayerDescent.lean#L14)
- [Reduction using the comparison lemma](../../lean/Inverse/Remaining.lean#L58)
- [Descent and cofinality](../../lean/Inverse/Correspondence.lean#L14)
