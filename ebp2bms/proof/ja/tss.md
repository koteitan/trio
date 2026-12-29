[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/tss.md) | [Chinese (Traditional)](../zh-Hant/tss.md) | [English](../en/tss.md) | [Japanese](../ja/tss.md) | [Korean](../ko/tss.md)

# トリオ数列システムの定義

[概要](../../README-ja.md) ・ [拡張ブーフホルツのψ](psi.md) ・ [翻訳写像](translation.md) ・ [主定理一覧](../../README-ja.md#主定理)

トリオ数列システムは BashicuHyudora 氏のバシク行列システム第 $`4`$ 版（BM4）を三行に制限したものである。
親と展開の式は Koteitan 氏の「[バシク行列の数式的定義](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義)」に従う。ここではコピー数そのものを $`n`$ とし、$`n=0`$ も許す。

自然数の三つ組を列とし、その有限列を $`M=C_0\cdots C_{\ell-1}`$ とする。
$`C_i=(a_{0i},a_{1i},a_{2i})`$ と書く。列番号と行番号は $`0`$ から始める。空行列を $`\varnothing`$ と書く。

## 親と祖先

列 $`i`$ の第 $`r`$ 行の親 $`P_r(i)`$ を次のように定める。

- $`r=0`$ ならば、$`i-1,i-2,\ldots,0`$ の順に調べ、初めて $`a_{0j}\lt a_{0i}`$ となる列 $`j`$ を $`P_0(i)`$ とする。
- $`r\gt 0`$ ならば、$`P_{r-1}(i),P_{r-1}^2(i),\ldots`$ の順に調べ、初めて $`a_{rj}\lt a_{ri}`$ となる列 $`j`$ を $`P_r(i)`$ とする。
- そのような列がなければ、$`P_r(i)=\bot`$ とする。$`\bot`$ に達したところで探索を終える。

$`j=P_r^k(i)`$ となる $`k\geq 0`$ があるとき、$`j\preceq_r i`$ と書く。特に $`i\preceq_r i`$ である。

## 展開

コピー数を $`n\in\mathbb N`$ とする。区間 $`[p,q)`$ の列を並べた行列を $`M[p:q]`$、行列の連結を $`\mathbin{\frown}`$ と書く。

- $`M=\varnothing`$ ならば停止する。
- $`M\ne\varnothing`$ のとき、$`x=\ell-1`$ とおく。
  - $`C_x=(0,0,0)`$ ならば、$`M[n]=M[0:x]`$。
  - $`C_x\ne(0,0,0)`$ ならば、$`t=\max\{r\mid a_{rx}\gt 0\}`$、$`p=P_t(x)`$ とおく。
    - $`p=\bot`$ ならば、$`M[n]=M[0:x]`$。
    - $`p\ne\bot`$ ならば、$`M[p:x]`$ を $`n`$ 回コピーする。第 $`k`$ コピー $`B_k`$ の列 $`i`$ に対応する第 $`r`$ 行の成分 $`b_{ri}^{(k)}`$ を、$`p\leq i\lt x`$、$`0\leq k\lt n`$ に対して次のように定める。
      - $`r\lt t`$ かつ $`p\preceq_r i`$ ならば、$`b_{ri}^{(k)}=a_{ri}+k(a_{rx}-a_{rp})`$。
      - それ以外ならば、$`b_{ri}^{(k)}=a_{ri}`$。
      - $`M[n]=M[0:p]\mathbin{\frown}B_0\mathbin{\frown}\cdots\mathbin{\frown}B_{n-1}`$。特に $`M[0]=M[0:p]`$。

例えば $`M=(0,0,0)(1,1,1)`$ のとき、$`t=2`$、$`p=0`$ である。
したがって $`M[3]=(0,0,0)(1,1,0)(2,2,0)`$ となる。

## 標準トリオ数列

端点を $`S=(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0)`$ とする。この端点を $`\mathrm{SRO}`$ とも書く。
標準トリオ数列の集合 $`\mathcal S`$ を次の条件を満たす最小の集合とする。

- $`S\in\mathcal S`$。
- $`M\in\mathcal S`$ かつ $`M\ne\varnothing`$ ならば、すべての $`n\in\mathbb N`$ に対し $`M[n]\in\mathcal S`$。

翻訳先を $`\mathcal M=\mathcal S\setminus\{S\}`$ とする。$`S[0]=(0,0,0)`$ なので、$`\varnothing\in\mathcal M`$ である。
行列の順序 $`\lt _{\mathrm{lex}}`$ は、列を第 $`0`$ 行、第 $`1`$ 行、第 $`2`$ 行の順で比べ、その列を左から比べる辞書式順序である。真の接頭辞は小さい方とする。
