[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/tss.md) | [Chinese (Traditional)](../zh-Hant/tss.md) | [English](../en/tss.md) | [Japanese](../ja/tss.md) | [Korean](../ko/tss.md)

# Definition of the Trio Sequence System

[Overview](../../README.md) · [Extended Buchholz ψ](psi.md) · [Translation](translation.md) · [Main theorems](../../README.md#main-theorems)

The Trio Sequence System restricts version $`4`$ of BashicuHyudora's Bashicu Matrix System (BM4) to three rows.
We follow Koteitan's [Mathematical definition of Bashicu matrices](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義) for parents and expansion. Here $`n`$ counts copies directly, and $`n=0`$ is allowed.

Each column is a triple of natural numbers. Let $`M=C_0\cdots C_{\ell-1}`$ be a finite sequence of columns.
Write $`C_i=(a_{0i},a_{1i},a_{2i})`$. Both columns and rows are indexed from $`0`$. Denote the empty matrix by $`\varnothing`$.

## Parents and ancestors

Define $`P_r(i)`$, the parent of column $`i`$ in row $`r`$, as follows.

- For $`r=0`$, scan $`i-1,i-2,\ldots,0`$ in order. Take the first column $`j`$ with $`a_{0j}\lt a_{0i}`$ as $`P_0(i)`$.
- For $`r\gt 0`$, scan $`P_{r-1}(i),P_{r-1}^2(i),\ldots`$ in order. Take the first column $`j`$ with $`a_{rj}\lt a_{ri}`$ as $`P_r(i)`$.
- If no such column exists, set $`P_r(i)=\bot`$. Stop the search on reaching $`\bot`$.

Write $`j\preceq_r i`$ if $`j=P_r^k(i)`$ for some $`k\geq 0`$. In particular, $`i\preceq_r i`$.

## Expansion

Let $`n\in\mathbb N`$ be the number of copies. Write $`M[p:q]`$ for the matrix of columns with indices in $`[p,q)`$, and $`\mathbin{\frown}`$ for concatenation.

- If $`M=\varnothing`$, stop.
- If $`M\ne\varnothing`$, set $`x=\ell-1`$.
  - If $`C_x=(0,0,0)`$, then $`M[n]=M[0:x]`$.
  - If $`C_x\ne(0,0,0)`$, set $`t=\max\{r\mid a_{rx}\gt 0\}`$ and $`p=P_t(x)`$.
    - If $`p=\bot`$, then $`M[n]=M[0:x]`$.
    - If $`p\ne\bot`$, make $`n`$ copies of $`M[p:x]`$. In copy number $`k`$, denoted by $`B_k`$, define the entry $`b_{ri}^{(k)}`$ corresponding to column $`i`$ and row $`r`$ as follows, for $`p\leq i\lt x`$ and $`0\leq k\lt n`$.
      - If $`r\lt t`$ and $`p\preceq_r i`$, then $`b_{ri}^{(k)}=a_{ri}+k(a_{rx}-a_{rp})`$.
      - Otherwise $`b_{ri}^{(k)}=a_{ri}`$.
      - Set $`M[n]=M[0:p]\mathbin{\frown}B_0\mathbin{\frown}\cdots\mathbin{\frown}B_{n-1}`$. In particular, $`M[0]=M[0:p]`$.

For instance, if $`M=(0,0,0)(1,1,1)`$, then $`t=2`$ and $`p=0`$.
Hence $`M[3]=(0,0,0)(1,1,0)(2,2,0)`$.

## Standard trio sequences

Define the endpoint by $`S=(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0)`$. We also denote it by $`\mathrm{SRO}`$.
The set $`\mathcal S`$ of standard trio sequences is the least set satisfying the following conditions.

- $`S\in\mathcal S`$.
- If $`M\in\mathcal S`$ and $`M\ne\varnothing`$, then $`M[n]\in\mathcal S`$ for every $`n\in\mathbb N`$.

The target of the translation is $`\mathcal M=\mathcal S\setminus\{S\}`$. Since $`S[0]=(0,0,0)`$, we have $`\varnothing\in\mathcal M`$.
The order $`\lt _{\mathrm{lex}}`$ on matrices is lexicographic. Compare columns from left to right, comparing their entries in row order $`0`$, $`1`$, $`2`$. A proper prefix is smaller.
