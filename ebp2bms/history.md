[← Back](../README.md) | [Chinese (Simplified)](history-zh-Hans.md) | [Chinese (Traditional)](history-zh-Hant.md) | [English](history.md) | [Japanese](history-ja.md) | [Korean](history-ko.md)

# Trio sequences and extended Buchholz ψ compared across definitions

- ← means the definition is unchanged from the column to its left.
- ◀ marks a value or condition left unspecified in the preceding column.
- ★ means that changing just this rule from the preceding version changes the result for some matrix.

| Rule | 1. [Ytosk's Fandom article](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO) | 2. Ytosk's Miro diagram (private) | 3. [JavaScript version by hemisemidemipresent](https://github.com/hemisemidemipresent/bms) | 4. [Our definition](proof/en/translation.md) |
|---|---|---|---|---|
| Date | 2020/9/6 | 2024/6/3 | [2026/5/19](https://github.com/hemisemidemipresent/bms/commit/3a36161111bd835a7dcfbf8321826a79d939387c) | 2026/12/29 |
| Empty matrix | Unspecified | ◀ $`0`$ | ← | ← |
| Subscript when component number $`2`$ is $`0`$ | Unspecified in the text ($`0`$ in the examples) | ◀ $`0`$ | ← | ← |
| Upgrade of the final column | Unspecified | ◀ None | ← | ← |
| No upgrade target among the next column or the ancestors | Unspecified | Unclear test after exhausting the candidates | ◀ No upgrade | ← |
| Suffix removed from $`\eta'`$ in normalization | No quotient and remainder | $`\eta'=\Omega_{\eta+1}\cdot\delta+\delta'`$, with no bound given for the remainder $`\delta'`$ | ◀ Remove the trailing run of principal terms below $`\Omega_{\eta+1}`$ | ← |
| Matrix value with several zero columns $`(0,0,0)`$ | Value of the first column | ★ Sum of the values of all zero columns | ← | ← |
| Equal entries in the parent test | Reject | ★ Accept (reading the inequality literally) | ★ Reject | ← |
| If a child $`(x,y,z)`$ of $`(a,b,c)`$ is an upgrade target and has children, when is $`(x,y,z)`$ excluded from the sum? | All its children have $`1`$ in component number $`3`$ | ★ Last child equals $`(a+1,b,1)`$ | ★ Last child equals $`(x+1,y,1)`$ | ← |
| Value used in the normalization rewrite | Inner argument under conditions including cofinality | ★ Quotient $`\delta`$ | ★ Part of $`\eta'`$ remaining after suffix removal | ← |
| Inverse $`F`$ (EBP to TSS) | Unspecified | ← | ← | ◀ Given a countable standard term $`X`$, [search](proof/en/translation.md#translating-terms-into-trio-sequences) for a standard trio sequence $`M`$ such that $`E(M)=X`$ |

# 1. [Ytosk's Fandom article](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO)

## Definition

Consider standard trio sequences $`M`$ below $`S`$ obtained by expanding the matrix $`S`$ given below.

```math
S=(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0).
```

Let $`M=C_0\cdots C_{\ell-1}`$ with $`C_i=(a_i,b_i,c_i)`$.
For column $`i`$ write $`v_i=v(M,i)`$ for its $`\psi`$-subscript and $`o_i=o(M,i)`$ for its value.
**The entire matrix takes the value of the first column, $`E(M)=o_0`$.** The value of the empty matrix is unspecified.

### Parents and children

Following the [BMS definition cited in the article](https://googology.fandom.com/wiki/Bashicu_matrix_system#Definition_with_mathematical_equations), define the parent $`P_r(i)`$ of column $`i`$ in row order $`r=0,1,2`$.

- For $`r=0`$, scan $`i-1,i-2,\ldots,0`$ and take the first column $`j`$ satisfying $`a_j\lt a_i`$ as $`P_0(i)`$.
- For $`r=1`$, scan $`P_0(i),P_0^2(i),\ldots`$ and take the first column $`j`$ satisfying $`b_j\lt b_i`$ as $`P_1(i)`$.
- For $`r=2`$, scan $`P_1(i),P_1^2(i),\ldots`$ and take the first column $`j`$ satisfying $`c_j\lt c_i`$ as $`P_2(i)`$.
- If there is no such column, the parent in this row does not exist.

The children of column $`i`$ form the set $`D_i=\{j\mid P_0(j)=i\}`$. Sums over columns use increasing column order throughout.

### Subscripts

Abbreviate the condition that column $`i+1`$ upgrades the preceding column $`i`$ by $`A_i`$.

```math
A_i\iff c_i=0\ \land\ c_{i+1}=1\ \land\ b_{i+1}=b_i\space
\land\ \exists m\,\bigl(P_1(i)\lt m\lt i\ \land\ C_m=C_{i+1}\bigr).
```

Let $`v_i`$ be the least ordinal satisfying all applicable conditions below.

- When $`c_i=0`$
  - $`v_i\geq v_{P_1(i)}+1`$.
  - If $`A_i`$, then $`v_i\geq v_{i+1}`$.
  - Take the greatest $`m`$ such that $`m=P_0^k(i)`$ for some $`k\geq 1`$, with $`c_m=1`$, $`c_{P_0(m)}=0`$ and $`b_m=b_i`$. If $`a_{i+1}\gt a_m`$, then $`v_i\geq v_m`$.
- When $`c_i=1`$
  - $`v_i\geq v_{P_2(i)}+\omega`$.
  - If $`j\in D_i`$ and $`c_j=1`$, then $`v_i\geq v_j`$.
  - If $`p=P_0(i)`$ and $`c_p=1`$, set $`M_{\lt i}=C_0\cdots C_{i-1}`$ and $`\Sigma_i=\sum_{j\in D_i}o_j`$. Then $`v_i\geq v(M_{\lt i},p)\cdot\omega^{\omega^{\Sigma_i}}`$.

For the three conditions under $`c_i=0`$, the text leaves three cases unspecified, respectively a missing parent $`P_1(i)`$, a missing next column and the absence of an eligible ancestor. In the example table columns with $`b_i=0`$ have subscript $`0`$.

### Column values

From the children $`i\in D_n`$ of column $`n`$ remove those meeting either condition below to obtain $`D_n^*`$.

- $`c_n=c_i=1`$.
- $`A_{i-1}`$ holds and $`c_j=1`$ for every $`j\in D_i`$. The latter condition also holds when $`D_i=\varnothing`$.

Write $`\sigma`$ for normalization. The value $`o_n`$ and the article's expression $`\mathrm{NSE}(M,n)`$ before normalization are given respectively by

```math
\begin{aligned}
o_n&=\sigma\left(\psi_{v_n}\left(\sum_{i\in D_n^*}o_i\right)\right),\cr
\mathrm{NSE}(M,n)&=\psi_{v_n}\left(\sum_{i\in D_n^*}\mathrm{NSE}(M,i)\right).
\end{aligned}
```

### Normalization

Put $`\sigma(0)=0`$. The article gives the following joint conditions for its two rewrite rules. Here $`\mathrm{cf}`$ denotes cofinality and $`\mathrm{card}`$ cardinality.

- $`\sigma(\gamma_1)\lt \sigma(\gamma_2)`$.
- For each $`i=1,2`$, we have $`\mathrm{cf}(\sigma(\gamma_i))\gt \max\{\Omega_{\sigma(\alpha)},\Omega_{\sigma(\beta)}\}`$.
- $`\mathrm{card}(\sigma(\gamma_3))\lt \Omega_{\beta+1}`$.
- $`\sigma(\gamma_4)\lt \sigma(\gamma_5)`$, $`\mathrm{cf}(\gamma_4)=\Omega_{\gamma_1}`$ and $`\mathrm{cf}(\gamma_5)=\Omega_{\gamma_2}`$.

Under these conditions,

```math
\begin{aligned}
\sigma\bigl(\psi_\alpha(\gamma_1+\psi_\beta(\gamma_2)+\gamma_3)\bigr)
&=\sigma\bigl(\psi_\alpha(\sigma(\gamma_2)+\sigma(\gamma_3))\bigr),\cr
\sigma\bigl(\psi_\alpha(\gamma_4+\psi_{\psi_\beta(\gamma_5)}(0)+\gamma_3)\bigr)
&=\sigma\bigl(\psi_{\sigma(\alpha)}(\sigma(\gamma_5)+\sigma(\gamma_3))\bigr).
\end{aligned}
```

When neither rewrite applies, use the following clauses.

- For a principal term, $`\sigma(\psi_\alpha(\gamma))=\psi_{\sigma(\alpha)}(\sigma(\gamma))`$.
- For a sum, $`\sigma(\alpha+\beta)=\sigma(\alpha)+\sigma(\beta)`$.

# 2. Ytosk's Miro diagram (private)

## Additions

- ◀ **Empty matrix**. Set $`E(\varnothing)=0`$.
- ◀ **Columns with $`0`$ in component number $`2`$**. If $`b_i=0`$, then $`v_i=0`$.
- ◀ **Final column**. Denote the upgrade target of column $`i`$ by $`U(i)`$. If $`i=\ell-1`$, set $`U(i)=-1`$. The symbol $`-1`$ denotes the absence of an upgrade target.

## Changes

### ★ Value of the whole matrix

The new rule uses every zero column in place of the first column alone.

```math
E(M)=\sigma\left(\sum_{\substack{0\leq i\lt \ell\cr  C_i=(0,0,0)}}o_i\right).
```

### ★ Parent test

Write $`M_{i,r}`$ for the entry in row $`r`$ of column $`i`$. The search order is the same as in Section $`1`$.

- For a candidate $`q`$, move on if $`M_{q,r}\gt M_{i,r}`$.
- If $`M_{q,r}\leq M_{i,r}`$, set $`P_r(i)=q`$. Reading the inequality in the diagram literally includes equal entries.

### ★ Excluding upgrade targets from the sum

If $`b_i=0`$, $`c_i=1`$ or $`i=\ell-1`$, set $`U(i)=-1`$. Otherwise put $`p=P_1(i)`$ and $`L=(a_p+1,b_i,c_p+1)`$.

- If $`P_1(i+1)=p`$ and $`C_{i+1}=L`$, then $`U(i)=i+1`$.
- Otherwise scan $`P_0(i),P_0^2(i),\ldots`$ in order and take as $`U(i)`$ the first column $`q`$ satisfying $`P_1(q)=p`$, $`C_q=L`$ and $`a_q\lt a_{i+1}`$. Section $`3`$ addresses what happens when candidates run out.

Set $`B_i=(a_i+1,b_i,1)`$. To obtain $`D_n^*`$, remove from the children $`i\in D_n`$ of column $`n`$ those satisfying either condition below.

- $`C_i=B_n`$.
- There exists $`k`$ with $`U(k)=i`$ and one of the following holds.
  - $`D_i=\varnothing`$.
  - $`D_i\ne\varnothing`$ and $`C_{\max D_i}=B_n`$. The reference column is the parent $`n`$.

### Subscripts and column values

With $`U(i)`$ and $`D_i^*`$ as above, compute $`v_i`$ and $`o_i`$ as follows.

- If $`b_i=0`$, then $`v_i=0`$.
- When $`b_i\gt 0`$ and $`c_i=0`$
  - If $`U(i)=-1`$, then $`v_i=v_{P_1(i)}+1`$.
  - If $`U(i)\geq 0`$, write $`\omega^\alpha`$ for the final additive principal term of $`v_{U(i)}`$ and set $`v_i=v_{P_1(i)}+\omega^\alpha`$.
- If $`b_i\gt 0`$ and $`c_i=1`$, put $`\rho=1+\sum_{j\in D_i,\ C_j=B_i}\omega^{\sum_{k\in D_j}o_k}`$ and set $`v_i=v_{P_1(i)}+\omega^\rho`$.
- In every case $`o_i=\psi_{v_i}\left(\sum_{j\in D_i^*}o_j\right)`$.

### ★ Value used in the normalization rewrite

Let $`\beta`$ be the processed part of the argument of $`\psi_\alpha`$ and $`\gamma`$ the remainder. Define $`s(\alpha,\beta,\gamma)`$ as follows.

- If $`\gamma=0`$, then $`s(\alpha,\beta,0)=\psi_\alpha(\beta)`$.
- If $`\gamma=\psi_\eta(\eta')+\gamma'`$, decompose $`\eta'=\Omega_{\eta+1}\cdot\delta+\delta'`$. The diagram gives no bound for the remainder $`\delta'`$.
  - If $`\beta\lt \eta'`$ and $`\gamma\gt \Omega_\alpha`$, use the quotient $`\delta`$ to set $`s(\alpha,\beta,\gamma)=s(\alpha,\delta+(\psi_\eta(\eta')-\psi_\eta(\delta)),\gamma')`$. Here $`-`$ denotes subtraction from the left.
  - Otherwise $`s(\alpha,\beta,\gamma)=s(\alpha,\beta+\psi_\eta(\eta'),\gamma')`$.

Define normalization by the following rules.

- $`\sigma(0)=0`$.
- $`\sigma(\psi_\beta(\gamma)+R)=s(\sigma(\beta),0,\sigma(\gamma))+\sigma(R)`$.

# 3. [hemisemidemipresent/bms](https://github.com/hemisemidemipresent/bms)

## Additions

### ◀ No upgrade target found

If neither the next column nor any ancestor qualifies, there is no upgrade target. In the notation of Section $`2`$ write $`U(i)=-1`$.
In this case $`b_i\gt 0`$ and $`c_i=0`$ give $`v_i=v_{P_1(i)}+1`$.

### ◀ Suffix removed during normalization

Write $`\eta'=Q_1+\cdots+Q_m`$ as a sum of principal terms. Remove the trailing run of terms below $`\Omega_{\eta+1}`$ and denote the remaining part by $`T`$.

- If every $`Q_j`$ is below $`\Omega_{\eta+1}`$, then $`T=0`$. This includes the empty sum.
- Otherwise put $`k=\max\{j\mid Q_j\geq\Omega_{\eta+1}\}`$ and $`T=Q_1+\cdots+Q_k`$.

## Changes

### ★ Parent test

- If $`M_{q,r}\geq M_{i,r}`$, move on to the next candidate.
- If $`M_{q,r}\lt M_{i,r}`$, set $`P_r(i)=q`$.

### ★ Excluding upgrade targets from the sum

Suppose child $`i`$ of column $`n`$ is an upgrade target and $`D_i\ne\varnothing`$. The reference column for the comparison with its last child changes from the parent $`n`$ to the column $`i`$ itself.

- In Section $`2`$ the exclusion condition is $`C_{\max D_i}=B_n=(a_n+1,b_n,1)`$.
- In Section $`3`$ the exclusion condition is $`C_{\max D_i}=B_i=(a_i+1,b_i,1)`$.

Columns with $`C_i=B_n`$ and upgrade targets with $`D_i=\varnothing`$ remain excluded.

### ★ Value used in the normalization rewrite

When $`\gamma=\psi_\eta(\eta')+\gamma'`$, $`\beta\lt \eta'`$ and $`\gamma\gt \Omega_\alpha`$, replace the quotient $`\delta`$ in Section $`2`$ by $`T`$ as defined above.

```math
s(\alpha,\beta,\gamma)
=s\bigl(\alpha,T\oplus(\psi_\eta(\eta')\ominus\psi_\eta(T)),\gamma'\bigr).
```

The operations $`\oplus`$ and $`\ominus`$ follow the [definitions for terms](proof/en/translation.md#operations-on-terms).

# 4. koteitan/trio

## Additions

### Conversion from TSS to EBP

Based on the evaluation rules in Section $`3`$, we define a map sending a standard trio sequence $`M\in\mathcal M`$ below SRO to a countable standard term $`E(M)\in\mathcal P`$ in the extended Buchholz $`\psi`$ notation.

```math
E\colon\mathcal M\longrightarrow\mathcal P,\qquad
M\longmapsto\Sigma(o_i\mid 0\leq i\lt \ell,\ C_i=(0,0,0)).
```

Our [definition of the TSS-to-EBP map](proof/en/translation.md#column-subscripts-and-values) adds the values $`o_i`$ of the zero columns in increasing column order, using the sum $`\Sigma`$ that [normalizes at every step](proof/en/translation.md#normalization).

## Changes

### Timing of normalization

Section $`3`$ normalizes only once, after adding the values of all the zero columns. We apply the same normalization $`\sigma`$ at every step.

- If $`V`$ is the right-hand side of the formula for the subscript $`v_i`$, set $`v_i=\sigma(V)`$.
- Sum from left to right, normalizing after each addition. Set $`\Sigma()=0`$ and $`\Sigma(X_1,\ldots,X_m,X)=\sigma(\Sigma(X_1,\ldots,X_m)\oplus X)`$.
- The column value is $`o_i=\sigma\bigl(\psi_{v_i}(\Sigma(o_j\mid j\in D_i^*))\bigr)`$.
- For the whole matrix use the same sum, giving $`E(M)=\Sigma(o_i\mid C_i=(0,0,0))`$.

### A nonstandard matrix with different results

The following matrix falls outside the [standard trio sequences](proof/en/tss.md#standard-trio-sequences). Applying the two evaluation rules gives different results.

```math
M=(0,0,0)(1,0,0)(2,0,0)(3,1,0)(1,0,0)(2,1,0).
```

Set $`A=\psi_0(\Omega_1)=\varepsilon_0`$ and $`B=\psi_0(A)`$. The difference arises when adding the values of the first column's two children.

- **Section $`3`$**. Before normalization the order of terms gives $`B\lt A`$, so $`B\oplus A=A`$. The final value is $`\sigma(\psi_0(A))=A=\varepsilon_0`$.
- **Our definition**. We obtain $`\sigma(B)=A`$ before addition, leaving $`A+A`$ in the sum. The final value is $`\sigma(\psi_0(A+A))=\psi_0(\Omega_1+\varepsilon_0)`$.

### Comparison on standard matrices

We have found no standard trio sequence below SRO for which Section $`3`$ and our definition give different final values. All $`15{,}891`$ matrices corresponding to countable standard terms with at most $`9`$ occurrences of $`\psi`$, including occurrences in subscripts, gave identical final values.
