[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/psi.md) | [Chinese (Traditional)](../zh-Hant/psi.md) | [English](../en/psi.md) | [Japanese](../ja/psi.md) | [Korean](../ko/psi.md)

# 拡張ブーフホルツのψに伴う順序数表記の定義

[概要](../../README-ja.md) ・ [トリオ数列システム](tss.md) ・ [翻訳写像](translation.md) ・ [主定理一覧](../../README-ja.md#主定理)

順序数上の崩壊関数 $`\psi_v(\alpha)`$ は Denis Maksudov 氏による拡張を用いる。
項・順序・標準形・基本列は P進大好きbot 氏の「[拡張Buchholz OCFに伴う順序数表記](https://googology.fandom.com/ja/wiki/ユーザーブログ:P進大好きbot/拡張Buchholz_OCFに伴う順序数表記)」に従う。
原記事の $`()`$ を $`0`$、$`\langle A,B\rangle`$ を $`\psi_A(B)`$、$`(X_1,\ldots,X_m)`$ を $`X_1+\cdots+X_m`$ と書く。

## 崩壊関数

$`\Omega_0=1`$ とし、$`v\gt 0`$ のとき $`\Omega_v`$ を濃度 $`\aleph_v`$ の最小の順序数とする。
順序数 $`\alpha`$ に関する超限再帰で、次の条件を満たす最小の集合を $`C_v(\alpha)`$ と定める。

- $`\xi\lt \Omega_v`$ ならば、$`\xi\in C_v(\alpha)`$。
- $`\xi,\eta\in C_v(\alpha)`$ ならば、$`\xi+\eta\in C_v(\alpha)`$。
- $`u,\xi\in C_v(\alpha)`$ かつ $`\xi\lt \alpha`$ ならば、$`\psi_u(\xi)\in C_v(\alpha)`$。

このとき $`\psi_v(\alpha)=\min\{\gamma\mid\gamma\notin C_v(\alpha)\}`$ とする。添字 $`u`$ も閉包の中で生成する。

## 項と順序

項の集合 $`T`$ と主項の集合 $`P`$ を次のように帰納的に定める。

- $`0\in T`$。
- $`A,B\in T`$ ならば、$`\psi_A(B)\in P`$。
- $`m\geq 1`$ かつ $`X_1,\ldots,X_m\in P`$ ならば、$`X_1+\cdots+X_m\in T`$。

空和を $`0`$ とする。$`\underline 0=0`$、$`1=\psi_0(0)`$、$`\omega=\psi_0(1)`$、$`\Omega_A=\psi_A(0)`$ と略記し、$`1`$ を $`n`$ 個並べた項を $`\underline n`$ と書く。
項 $`X`$ が表す順序数 $`\lVert X\rVert`$ を次のように定める。

- $`\lVert 0\rVert=0`$。
- $`X=\psi_A(B)+R`$ ならば、$`\lVert X\rVert=\psi_{\lVert A\rVert}(\lVert B\rVert)+\lVert R\rVert`$。

$`X,Y\in T`$ に対し、$`X\lt Y`$ を再帰的に定める。

- $`X=0`$ ならば、$`X\lt Y\iff Y\ne 0`$。
- $`X\ne 0`$ かつ $`Y=0`$ ならば、$`X\lt Y`$ は偽。
- $`X=\psi_A(B)+R`$ かつ $`Y=\psi_C(D)+S`$ とする。
  - $`A\ne C`$ ならば、$`X\lt Y\iff A\lt C`$。
  - $`A=C`$ かつ $`B\ne D`$ ならば、$`X\lt Y\iff B\lt D`$。
  - $`A=C`$ かつ $`B=D`$ ならば、$`X\lt Y\iff R\lt S`$。

## 標準形

$`U,X\in T`$ に対し、成分の集合 $`G_U(X)`$ を再帰的に定める。

- $`X=0`$ ならば、$`G_U(X)=\varnothing`$。
- $`X=\psi_A(B)+R`$ とする。
  - $`A\lt U`$ ならば、$`G_U(X)=G_U(R)`$。
  - $`U\leq A`$ ならば、$`G_U(X)=\{B\}\cup G_U(B)\cup G_U(A)\cup G_U(R)`$。

標準項の集合 $`\mathrm{OT}`$ を次のように定める。

- $`0\in\mathrm{OT}`$。
- 主項 $`\psi_A(B)`$ が標準項であるのは、$`A,B\in\mathrm{OT}`$ かつ $`\forall Z\in G_A(B),\ Z\lt B`$ のとき、かつそのときに限る。
- 主項の和 $`X_1+\cdots+X_m`$ が標準項であるのは、すべての $`X_i`$ が標準項で、$`X_1\geq\cdots\geq X_m`$ のとき、かつそのときに限る。

翻訳する項全体を $`\mathcal P=\{X\in\mathrm{OT}\mid X\lt \Omega_1\}`$ とする。例えば $`\Omega_1`$ は引数には現れるが、$`\Omega_1`$ 自身は $`\mathcal P`$ に属さない。

## 基本列

$`X,Y\in T`$ に対し、$`\mathrm{dom}(X)`$ と $`X[Y]`$ を次のように定める。
以下では $`d(X)=\mathrm{dom}(X)`$ と略記する。和の記号は項の列の連結を表す。

- $`X=0`$ ならば、$`d(X)=0`$、$`X[Y]=0`$。
- $`X=Q+R`$、$`Q\in P`$、$`R\ne 0`$ ならば、$`d(X)=d(R)`$、$`X[Y]=Q+R[Y]`$。
- $`X=\psi_A(B)`$ とする。
  - $`d(B)=0`$ とする。
    - $`d(A)=0`$ ならば、$`d(X)=X`$、$`X[Y]=0`$。
    - $`d(A)=1`$ ならば、$`d(X)=X`$、$`X[Y]=Y`$。
    - $`d(A)\notin\{0,1\}`$ ならば、$`d(X)=d(A)`$、$`X[Y]=\psi_{A[Y]}(0)`$。
  - $`d(B)=1`$ ならば、$`d(X)=\omega`$ とする。
    - $`Y=\underline n`$ ならば、$`X[Y]=\underbrace{\psi_A(B[0])+\cdots+\psi_A(B[0])}_{n\text{ 個}}`$。
    - それ以外ならば、$`X[Y]=0`$。
  - $`d(B)=\omega`$ ならば、$`d(X)=\omega`$、$`X[Y]=\psi_A(B[Y])`$。
  - $`d(B)\notin\{0,1,\omega\}`$ とする。
    - $`d(B)\lt X`$ ならば、$`d(X)=d(B)`$、$`X[Y]=\psi_A(B[Y])`$。
    - $`X\leq d(B)`$ ならば、$`d(X)=\omega`$ とする。$`d(B)`$ の先頭の主項の添字を $`Z`$、$`U=Z[0]`$ とおく。
      - $`W_0=\psi_U(0)`$、$`W_{n+1}=\psi_U(B[W_n])`$ と定める。
      - $`Y=\underline n`$ ならば、$`X[Y]=\psi_A(B[W_n])`$。
      - それ以外ならば、$`X[Y]=\psi_A(B[W_0])`$。

$`X\in\mathcal P`$ の自然数 $`n`$ による展開を $`X[n]`$ と書く。$`0`$ では停止する。

- $`d(X)=1`$ ならば、どの $`n`$ に対しても $`X[n]=X[\underline 0]`$。
- $`d(X)=\omega`$ ならば、$`X[n]=X[\underline n]`$。

例えば $`\omega[n]=\underline n`$、$`(\omega+1)[n]=\omega`$ である。
