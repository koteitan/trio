[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/translation.md) | [Chinese (Traditional)](../zh-Hant/translation.md) | [English](../en/translation.md) | [Japanese](../ja/translation.md) | [Korean](../ko/translation.md)

# 翻訳写像の定義

[概要](../../README-ja.md) ・ [拡張ブーフホルツのψ](psi.md) ・ [トリオ数列システム](tss.md) ・ [主定理一覧](../../README-ja.md#主定理)

まず行列から項を得る評価 $`E`$ を定め、次に評価が指定した項になる行列を求める翻訳 $`F`$ を定める。
行列から項への評価は [Ytosk 氏の方法](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO)に基づき、各段で項を標準化する。以下の式と原記事の最小性条件との一般的な同値性は未証明である。

## 項の演算

主項の列の連結と、順序数の加法に対応する演算を区別する。後者を $`X\oplus Y`$ と書き、補助演算 $`X\ominus Y`$ とともに次のように定める。

- $`X=0`$ ならば、$`X\oplus Y=Y`$、$`X\ominus Y=0`$。
- $`Y=0`$ ならば、$`X\oplus Y=X`$、$`X\ominus Y=X`$。
- $`X=Q+R`$、$`Y=Q'+R'`$、$`Q,Q'\in P`$ とする。
  - $`Q\lt Q'`$ ならば、$`X\oplus Y=Y`$。それ以外ならば、$`X\oplus Y=Q+(R\oplus Y)`$。
  - $`Q\gt Q'`$ ならば、$`X\ominus Y=X`$。それ以外ならば、$`X\ominus Y=R\ominus R'`$。

先頭と末尾を切り出す演算 $`H_U,K_U,L`$ を次のように定める。

- $`X=0`$ ならば、$`H_U(X)=K_U(X)=L(X)=0`$。
- $`X=Q+R`$、$`Q\in P`$ とする。
  - $`Q\lt \Omega_U`$ ならば、$`H_U(X)=0`$。それ以外ならば、$`H_U(X)=Q+H_U(R)`$。
  - $`K_U(R)=0`$ かつ $`Q\lt \Omega_U`$ ならば、$`K_U(X)=0`$。それ以外ならば、$`K_U(X)=Q+K_U(R)`$。
  - $`R=0`$ ならば、$`L(X)=Q`$。それ以外ならば、$`L(X)=L(R)`$。

$`\omega`$ 冪を表す項 $`W(X)`$ を次のように定める。

- $`X\lt \psi_0(\Omega_1)`$ ならば、$`W(X)=\psi_0(X)`$。
- それ以外ならば、$`X=\psi_A(B)+R`$、$`D=H_{A\oplus 1}(B)`$ とおき、$`W(X)=\psi_A(D\oplus(X\ominus\psi_A(D)))`$。

## 標準化

$`\psi_A`$ の引数を左から組み立てる。すでに処理した部分を $`B`$、残りを $`X`$ とし、$`J_A(B,X)`$ を次のように定める。

- $`X=0`$ ならば、$`J_A(B,X)=\psi_A(B)`$。
- $`X=\psi_U(V)+R`$ とする。
  - $`B\lt V`$ かつ $`\Omega_A\lt X`$ ならば、$`D=K_{U\oplus 1}(V)`$ とおき、$`J_A(B,X)=J_A(D\oplus(\psi_U(V)\ominus\psi_U(D)),R)`$。
  - それ以外ならば、$`J_A(B,X)=J_A(B\oplus\psi_U(V),R)`$。

標準化 $`\sigma`$ を再帰的に定める。

- $`\sigma(0)=0`$。
- $`X=\psi_A(B)+R`$ ならば、$`\sigma(X)=J_{\sigma(A)}(0,\sigma(B))\oplus\sigma(R)`$。

有限列の和 $`\Sigma(X_1,\ldots,X_m)`$ は左から順に標準化する。

- $`\Sigma()=0`$。
- $`\Sigma(X_1,\ldots,X_m,X)=\sigma(\Sigma(X_1,\ldots,X_m)\oplus X)`$。

列番号にわたる $`\Sigma`$ は、列番号の小さい順で計算する。以下では、和の対象から除いた列には $`0`$ を入れて同じ手順を適用する。

## 列の添字と値

列 $`i`$ の子の集合を $`D_i=\{j\mid P_0(j)=i\}`$、特別な形の列を $`B_i=(a_{0i}+1,a_{1i},1)`$ とおく。

添字を引き上げる列 $`U(i)`$ を次のように定める。

- $`a_{1i}=0`$、$`a_{2i}=1`$、$`i+1=\ell`$、$`P_1(i)=\bot`$ のいずれかならば、$`U(i)=\bot`$。
- それ以外ならば、$`p=P_1(i)`$、$`C=(a_{0p}+1,a_{1i},a_{2p}+1)`$ とおく。
  - $`P_1(i+1)=p`$ かつ $`C_{i+1}=C`$ ならば、$`U(i)=i+1`$。
  - それ以外ならば、$`P_0(i),P_0^2(i),\ldots`$ の順に調べ、$`P_1(j)=p`$、$`C_j=C`$、$`a_{0j}\lt a_{0,i+1}`$ をすべて満たす最初の $`j`$ を $`U(i)`$ とする。
  - そのような $`j`$ がなければ、$`U(i)=\bot`$。

子 $`j\in D_i`$ のうち、次のいずれかに当たるものを除いた集合を $`D_i^*`$ とする。

- $`C_j=B_i`$。
- ある $`k`$ について $`U(k)=j`$ であり、さらに次のどちらかが成り立つ。
  - $`D_j=\varnothing`$。
  - $`D_j\ne\varnothing`$ かつ $`C_{\max D_j}=B_j`$。

列 $`i`$ の添字 $`v_i`$ と値 $`o_i`$ を同時に定める。$`v_\bot=0`$ とする。

- $`a_{1i}=0`$ ならば、$`v_i=0`$。
- $`a_{1i}\gt 0`$ かつ $`a_{2i}=0`$ とする。
  - $`U(i)=\bot`$ ならば、$`v_i=\sigma(v_{P_1(i)}\oplus 1)`$。
  - $`U(i)\ne\bot`$ ならば、$`v_i=\sigma(v_{P_1(i)}\oplus L(v_{U(i)}))`$。
- $`a_{1i}\gt 0`$ かつ $`a_{2i}\gt 0`$ とする。
  - $`D_i`$ のすべての子を $`j_1\lt \cdots\lt j_m`$ と並べる。各 $`j\in D_i`$ について次のように定める。
    - $`C_j=B_i`$ ならば、$`T_j=W(\Sigma(o_k\mid k\in D_j))`$。
    - $`C_j\ne B_i`$ ならば、$`T_j=0`$。
  - $`v_i=\sigma(v_{P_1(i)}\oplus W(\Sigma(1,T_{j_1},\ldots,T_{j_m})))`$。
- いずれの場合も、$`o_i=\sigma(\psi_{v_i}(\Sigma(o_j\mid j\in D_i^*)))`$。

$`v_i,o_i`$ の各々に自然数 $`h(v_i),h(o_i)`$ を割り当て、右辺に現れる値の番号が左辺の番号よりも真に小さくなることを要求する。例えば $`h(v_i)\lt h(o_i)`$ であり、$`j\in D_i^*`$ ならば $`h(o_j)\lt h(o_i)`$ である。
この条件により、式を循環させずに計算できる。行列全体の評価は零列の値の和である。

```math
E(M)=\Sigma(o_i\mid 0\leq i\lt \ell,\ C_i=(0,0,0)).
```

例えば $`M=(0,0,0)(1,1,1)`$ では、$`v_1=W(1)=\omega`$、$`o_1=\psi_\omega(0)=\Omega_\omega`$ である。
$`v_0=0`$ かつ $`D_0^*=\{1\}`$ なので、$`E(M)=o_0=\psi_0(\Omega_\omega)`$ となる。
一方、$`M=(0,0,0)(0,0,0)`$ では零列が二つあり、$`E(M)=1+1=2`$ となる。

## 項からトリオ数列への翻訳

$`X\in\mathcal P`$ を固定する。$`M\in\mathcal S`$ から始めて深さとコピー数を制限した探索を $`F_k(X,M)`$ と書く。
$`\bot`$ はこの上限では見つからなかったことを表す。

- $`k=0`$ ならば、$`F_0(X,M)=\bot`$。
- $`k\gt 0`$ とする。
  - $`M\ne S`$ かつ $`E(M)=X`$ ならば、$`F_k(X,M)=M`$。
  - それ以外ならば、$`I=\{i\in\mathbb N\mid i\lt k,\ X\leq E(M[i])\}`$ とおく。
    - $`I=\varnothing`$ ならば、$`F_k(X,M)=\bot`$。
    - $`I\ne\varnothing`$ ならば、$`F_k(X,M)=F_{k-1}(X,M[\min I])`$。

ただし空行列では探索用に $`\varnothing[i]=\varnothing`$ とする。これは展開の一手に数えない。
上限を $`1,2,\ldots`$ と増やし、最初に成功したときの行列を返す。

```math
k_X=\min\{k\geq 1\mid F_k(X,S)\ne\bot\},\qquad F(X)=F_{k_X}(X,S).
```

[探索の停止性](graph.md)により、すべての $`X\in\mathcal P`$ に対して $`k_X`$ が存在する。

例えば $`X=0`$ では、最初に調べる $`S[0]=(0,0,0)`$ の評価は $`1`$ である。次に $`(0,0,0)[0]=\varnothing`$ の評価が $`0`$ になる。
上限には最後の等号の検査も含むので、$`F_1(0,S)=F_2(0,S)=\bot`$、$`F_3(0,S)=\varnothing`$ となる。
