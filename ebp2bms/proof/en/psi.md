[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/psi.md) | [Chinese (Traditional)](../zh-Hant/psi.md) | [English](../en/psi.md) | [Japanese](../ja/psi.md) | [Korean](../ko/psi.md)

# Ordinal notation for extended Buchholz ψ

[Overview](../../README.md) · [Trio Sequence System](tss.md) · [Translation](translation.md) · [Main theorems](../../README.md#main-theorems)

We use Denis Maksudov's extension of the ordinal collapsing function $`\psi_v(\alpha)`$.
Terms, order, normal forms and fundamental sequences follow P進大好きbot's [Ordinal notation associated with the extended Buchholz OCF](https://googology.fandom.com/ja/wiki/ユーザーブログ:P進大好きbot/拡張Buchholz_OCFに伴う順序数表記).
We write $`0`$ for $`()`$, $`\psi_A(B)`$ for $`\langle A,B\rangle`$, and $`X_1+\cdots+X_m`$ for $`(X_1,\ldots,X_m)`$ in the original article.

## Collapsing function

Set $`\Omega_0=1`$. For $`v\gt 0`$, let $`\Omega_v`$ be the least ordinal of cardinality $`\aleph_v`$.
By transfinite recursion on the ordinal $`\alpha`$, define $`C_v(\alpha)`$ as the least set satisfying the following conditions.

- If $`\xi\lt \Omega_v`$, then $`\xi\in C_v(\alpha)`$.
- If $`\xi,\eta\in C_v(\alpha)`$, then $`\xi+\eta\in C_v(\alpha)`$.
- If $`u,\xi\in C_v(\alpha)`$ and $`\xi\lt \alpha`$, then $`\psi_u(\xi)\in C_v(\alpha)`$.

Now set $`\psi_v(\alpha)=\min\{\gamma\mid\gamma\notin C_v(\alpha)\}`$. The closure also generates the subscript $`u`$.

## Terms and order

Define the set $`T`$ of terms and the set $`P`$ of principal terms inductively.

- $`0\in T`$.
- If $`A,B\in T`$, then $`\psi_A(B)\in P`$.
- If $`m\geq 1`$ and $`X_1,\ldots,X_m\in P`$, then $`X_1+\cdots+X_m\in T`$.

The empty sum is $`0`$. We abbreviate $`\underline 0=0`$, $`1=\psi_0(0)`$, $`\omega=\psi_0(1)`$ and $`\Omega_A=\psi_A(0)`$, and write $`\underline n`$ for the term consisting of $`n`$ copies of $`1`$.
Define the ordinal $`\lVert X\rVert`$ denoted by a term $`X`$ as follows.

- $`\lVert 0\rVert=0`$.
- If $`X=\psi_A(B)+R`$, then $`\lVert X\rVert=\psi_{\lVert A\rVert}(\lVert B\rVert)+\lVert R\rVert`$.

For $`X,Y\in T`$ define $`X\lt Y`$ recursively.

- If $`X=0`$, then $`X\lt Y\iff Y\ne 0`$.
- If $`X\ne 0`$ and $`Y=0`$, then $`X\lt Y`$ is false.
- Suppose $`X=\psi_A(B)+R`$ and $`Y=\psi_C(D)+S`$.
  - If $`A\ne C`$, then $`X\lt Y\iff A\lt C`$.
  - If $`A=C`$ and $`B\ne D`$, then $`X\lt Y\iff B\lt D`$.
  - If $`A=C`$ and $`B=D`$, then $`X\lt Y\iff R\lt S`$.

## Normal forms

For $`U,X\in T`$ define the set of components $`G_U(X)`$ recursively.

- If $`X=0`$, then $`G_U(X)=\varnothing`$.
- Suppose $`X=\psi_A(B)+R`$.
  - If $`A\lt U`$, then $`G_U(X)=G_U(R)`$.
  - If $`U\leq A`$, then $`G_U(X)=\{B\}\cup G_U(B)\cup G_U(A)\cup G_U(R)`$.

Define the set $`\mathrm{OT}`$ of standard terms as follows.

- $`0\in\mathrm{OT}`$.
- A principal term $`\psi_A(B)`$ is standard if and only if $`A,B\in\mathrm{OT}`$ and $`\forall Z\in G_A(B),\ Z\lt B`$.
- A sum $`X_1+\cdots+X_m`$ of principal terms is standard if and only if every $`X_i`$ is standard and $`X_1\geq\cdots\geq X_m`$.

The terms to translate form the set $`\mathcal P=\{X\in\mathrm{OT}\mid X\lt \Omega_1\}`$. For instance, $`\Omega_1`$ may occur in an argument, but $`\Omega_1`$ itself does not belong to $`\mathcal P`$.

## Fundamental sequences

For $`X,Y\in T`$ define $`\mathrm{dom}(X)`$ and $`X[Y]`$ as follows.
We abbreviate $`d(X)=\mathrm{dom}(X)`$. Addition here denotes concatenation of sequences of terms.

- If $`X=0`$, set $`d(X)=0`$ and $`X[Y]=0`$.
- If $`X=Q+R`$, $`Q\in P`$ and $`R\ne 0`$, set $`d(X)=d(R)`$ and $`X[Y]=Q+R[Y]`$.
- Suppose $`X=\psi_A(B)`$.
  - Suppose $`d(B)=0`$.
    - If $`d(A)=0`$, set $`d(X)=X`$ and $`X[Y]=0`$.
    - If $`d(A)=1`$, set $`d(X)=X`$ and $`X[Y]=Y`$.
    - If $`d(A)\notin\{0,1\}`$, set $`d(X)=d(A)`$ and $`X[Y]=\psi_{A[Y]}(0)`$.
  - If $`d(B)=1`$, set $`d(X)=\omega`$.
    - If $`Y=\underline n`$, then $`X[Y]=\underbrace{\psi_A(B[0])+\cdots+\psi_A(B[0])}_{n\text{ copies}}`$.
    - Otherwise $`X[Y]=0`$.
  - If $`d(B)=\omega`$, set $`d(X)=\omega`$ and $`X[Y]=\psi_A(B[Y])`$.
  - Suppose $`d(B)\notin\{0,1,\omega\}`$.
    - If $`d(B)\lt X`$, set $`d(X)=d(B)`$ and $`X[Y]=\psi_A(B[Y])`$.
    - If $`X\leq d(B)`$, set $`d(X)=\omega`$. Let $`Z`$ be the subscript of the leading principal term of $`d(B)`$, and set $`U=Z[0]`$.
      - Define $`W_0=\psi_U(0)`$ and $`W_{n+1}=\psi_U(B[W_n])`$.
      - If $`Y=\underline n`$, then $`X[Y]=\psi_A(B[W_n])`$.
      - Otherwise $`X[Y]=\psi_A(B[W_0])`$.

Write $`X[n]`$ for the expansion of $`X\in\mathcal P`$ at a natural number $`n`$. Expansion stops at $`0`$.

- If $`d(X)=1`$, then $`X[n]=X[\underline 0]`$ for every $`n`$.
- If $`d(X)=\omega`$, then $`X[n]=X[\underline n]`$.

For example, $`\omega[n]=\underline n`$ and $`(\omega+1)[n]=\omega`$.
