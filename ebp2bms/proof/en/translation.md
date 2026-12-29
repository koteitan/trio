[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/translation.md) | [Chinese (Traditional)](../zh-Hant/translation.md) | [English](../en/translation.md) | [Japanese](../ja/translation.md) | [Korean](../ko/translation.md)

# Definition of the translation

[Overview](../../README.md) · [Extended Buchholz ψ](psi.md) · [Trio Sequence System](tss.md) · [Main theorems](../../README.md#main-theorems)

First we define the evaluation $`E`$ that sends a matrix to a term. We then define the translation $`F`$ that finds a matrix evaluating to a given term.
Evaluation follows [Ytosk’s method](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO) with normalization at each step. Equivalence of the formulas below to the minimality conditions in the original article remains unproved in general.

## Operations on terms

We distinguish concatenation of sequences of principal terms from the operation corresponding to ordinal addition. Denote the latter by $`X\oplus Y`$ and define it together with the auxiliary operation $`X\ominus Y`$.

- If $`X=0`$, then $`X\oplus Y=Y`$ and $`X\ominus Y=0`$.
- If $`Y=0`$, then $`X\oplus Y=X`$ and $`X\ominus Y=X`$.
- Suppose $`X=Q+R`$, $`Y=Q'+R'`$ and $`Q,Q'\in P`$.
  - If $`Q\lt Q'`$, then $`X\oplus Y=Y`$. Otherwise $`X\oplus Y=Q+(R\oplus Y)`$.
  - If $`Q\gt Q'`$, then $`X\ominus Y=X`$. Otherwise $`X\ominus Y=R\ominus R'`$.

Define the operations $`H_U,K_U,L`$ for extracting initial and final parts as follows.

- If $`X=0`$, then $`H_U(X)=K_U(X)=L(X)=0`$.
- Suppose $`X=Q+R`$ and $`Q\in P`$.
  - If $`Q\lt \Omega_U`$, then $`H_U(X)=0`$. Otherwise $`H_U(X)=Q+H_U(R)`$.
  - If $`K_U(R)=0`$ and $`Q\lt \Omega_U`$, then $`K_U(X)=0`$. Otherwise $`K_U(X)=Q+K_U(R)`$.
  - If $`R=0`$, then $`L(X)=Q`$. Otherwise $`L(X)=L(R)`$.

Define the term $`W(X)`$ for exponentiation with base $`\omega`$ as follows.

- If $`X\lt \psi_0(\Omega_1)`$, then $`W(X)=\psi_0(X)`$.
- Otherwise put $`X=\psi_A(B)+R`$ and $`D=H_{A\oplus 1}(B)`$, and set $`W(X)=\psi_A(D\oplus(X\ominus\psi_A(D)))`$.

## Normalization

Build the argument of $`\psi_A`$ from the left. With $`B`$ the part already processed and $`X`$ the remainder, define $`J_A(B,X)`$ as follows.

- If $`X=0`$, then $`J_A(B,X)=\psi_A(B)`$.
- Suppose $`X=\psi_U(V)+R`$.
  - If $`B\lt V`$ and $`\Omega_A\lt X`$, put $`D=K_{U\oplus 1}(V)`$ and set $`J_A(B,X)=J_A(D\oplus(\psi_U(V)\ominus\psi_U(D)),R)`$.
  - Otherwise $`J_A(B,X)=J_A(B\oplus\psi_U(V),R)`$.

Define normalization $`\sigma`$ recursively.

- $`\sigma(0)=0`$.
- If $`X=\psi_A(B)+R`$, then $`\sigma(X)=J_{\sigma(A)}(0,\sigma(B))\oplus\sigma(R)`$.

Normalize the sum $`\Sigma(X_1,\ldots,X_m)`$ of a finite sequence from left to right.

- $`\Sigma()=0`$.
- $`\Sigma(X_1,\ldots,X_m,X)=\sigma(\Sigma(X_1,\ldots,X_m)\oplus X)`$.

Compute $`\Sigma`$ over columns in increasing index order. For columns excluded from the sum, insert $`0`$ and apply the same procedure.

## Column subscripts and values

For column $`i`$ let $`D_i=\{j\mid P_0(j)=i\}`$ be its set of children and $`B_i=(a_{0i}+1,a_{1i},1)`$ the column of special form.

Define the column $`U(i)`$ that upgrades the subscript as follows.

- If any of $`a_{1i}=0`$, $`a_{2i}=1`$, $`i+1=\ell`$ or $`P_1(i)=\bot`$ holds, set $`U(i)=\bot`$.
- Otherwise put $`p=P_1(i)`$ and $`C=(a_{0p}+1,a_{1i},a_{2p}+1)`$.
  - If $`P_1(i+1)=p`$ and $`C_{i+1}=C`$, then $`U(i)=i+1`$.
  - Otherwise examine $`P_0(i),P_0^2(i),\ldots`$ in order. Take as $`U(i)`$ the first $`j`$ satisfying $`P_1(j)=p`$, $`C_j=C`$ and $`a_{0j}\lt a_{0,i+1}`$.
  - If no such $`j`$ exists, set $`U(i)=\bot`$.

From the children $`j\in D_i`$ remove those satisfying either condition below. Denote the remaining set by $`D_i^*`$.

- $`C_j=B_i`$.
- There exists $`k`$ with $`U(k)=j`$ and one of the following holds.
  - $`D_j=\varnothing`$.
  - $`D_j\ne\varnothing`$ and $`C_{\max D_j}=B_j`$.

Define the subscript $`v_i`$ and value $`o_i`$ of column $`i`$ simultaneously. Put $`v_\bot=0`$.

- If $`a_{1i}=0`$, then $`v_i=0`$.
- Suppose $`a_{1i}\gt 0`$ and $`a_{2i}=0`$.
  - If $`U(i)=\bot`$, then $`v_i=\sigma(v_{P_1(i)}\oplus 1)`$.
  - If $`U(i)\ne\bot`$, then $`v_i=\sigma(v_{P_1(i)}\oplus L(v_{U(i)}))`$.
- Suppose $`a_{1i}\gt 0`$ and $`a_{2i}\gt 0`$.
  - List all children in $`D_i`$ as $`j_1\lt \cdots\lt j_m`$. For each $`j\in D_i`$ define the following.
    - If $`C_j=B_i`$, then $`T_j=W(\Sigma(o_k\mid k\in D_j))`$.
    - If $`C_j\ne B_i`$, then $`T_j=0`$.
  - $`v_i=\sigma(v_{P_1(i)}\oplus W(\Sigma(1,T_{j_1},\ldots,T_{j_m})))`$.
- In all cases $`o_i=\sigma(\psi_{v_i}(\Sigma(o_j\mid j\in D_i^*)))`$.

Assign natural numbers $`h(v_i),h(o_i)`$ to $`v_i,o_i`$ respectively. Require that the number of every value on the right be strictly smaller than that of the value on the left. For example, $`h(v_i)\lt h(o_i)`$ and, if $`j\in D_i^*`$, then $`h(o_j)\lt h(o_i)`$.
This condition rules out circular calculations. The value of the matrix is the sum of the values of its zero columns.

```math
E(M)=\Sigma(o_i\mid 0\leq i\lt \ell,\ C_i=(0,0,0)).
```

For example, if $`M=(0,0,0)(1,1,1)`$, then $`v_1=W(1)=\omega`$ and $`o_1=\psi_\omega(0)=\Omega_\omega`$.
Since $`v_0=0`$ and $`D_0^*=\{1\}`$, we obtain $`E(M)=o_0=\psi_0(\Omega_\omega)`$.
For $`M=(0,0,0)(0,0,0)`$ there are two zero columns, so $`E(M)=1+1=2`$.

## Translating terms into trio sequences

Fix $`X\in\mathcal P`$. Write $`F_k(X,M)`$ for a search starting at $`M\in\mathcal S`$ with bounds on depth and number of copies.
The symbol $`\bot`$ means the search failed within this bound.

- If $`k=0`$, then $`F_0(X,M)=\bot`$.
- Suppose $`k\gt 0`$.
  - If $`M\ne S`$ and $`E(M)=X`$, then $`F_k(X,M)=M`$.
  - Otherwise put $`I=\{i\in\mathbb N\mid i\lt k,\ X\leq E(M[i])\}`$.
    - If $`I=\varnothing`$, then $`F_k(X,M)=\bot`$.
    - If $`I\ne\varnothing`$, then $`F_k(X,M)=F_{k-1}(X,M[\min I])`$.

For the search only, put $`\varnothing[i]=\varnothing`$. This does not count as an expansion step.
Try bounds $`1,2,\ldots`$ in increasing order and return the matrix at the first success.

```math
k_X=\min\{k\geq 1\mid F_k(X,S)\ne\bot\},\qquad F(X)=F_{k_X}(X,S).
```

By [termination of the search](graph.md), $`k_X`$ exists for every $`X\in\mathcal P`$.

For example, if $`X=0`$, the first candidate $`S[0]=(0,0,0)`$ evaluates to $`1`$. Next $`(0,0,0)[0]=\varnothing`$ evaluates to $`0`$.
The bound also covers the final equality test, so $`F_1(0,S)=F_2(0,S)=\bot`$ and $`F_3(0,S)=\varnothing`$.
