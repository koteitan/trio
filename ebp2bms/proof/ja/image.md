[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/image.md) | [Chinese (Traditional)](../zh-Hant/image.md) | [English](../en/image.md) | [Japanese](../ja/image.md) | [Korean](../ko/image.md)

# 三行行列全体における像の特徴付け

[主定理一覧](../../README-ja.md#主定理)

三行行列全体を $`\mathcal A=\bigcup_{\ell\geq 0}(\mathbb N^3)^\ell`$ とする。
$`F`$ の値を $`\mathcal A`$ の元として見たとき、

```math
M\in F(\mathcal P)\iff M\in\mathcal S\ \land\ M\ne S.
```

## 証明

### 必要性

$`M=F(X)`$ とする。探索は $`S`$ から始め、各段で行列をその展開先に置き換えるので、[標準トリオ数列の定義](tss.md#標準トリオ数列)からすべての候補が $`\mathcal S`$ に属する。
探索は $`S`$ 自身を答えとして返さない。したがって $`M\in\mathcal S\setminus\{S\}`$ である。

### 十分性

$`M\in\mathcal S`$ かつ $`M\ne S`$ とする。このとき $`M\in\mathcal M`$ なので、$`X=E(M)`$ は可算標準項である。
[全単射](equivalence.md)により $`F(X)=F(E(M))=M`$ となる。

### 端点を除く理由

$`S`$ では、添字と列の値の依存が循環する。列番号を $`0`$ から数えると、

- $`v_1`$ は $`C_2=B_1`$ を通じて、列 $`2`$ の子の値 $`o_3`$ を使う。
- $`o_3`$ は $`v_3`$ を使う。
- $`P_1(3)=0`$ であり、$`U(3)=1`$ なので、$`v_3`$ は $`v_1`$ を使う。

したがって依存の番号に $`h(v_1)\gt h(o_3)\gt h(v_3)\gt h(v_1)`$ が必要になり、矛盾する。
このため $`S`$ 自身には評価を割り当てられない。

## lean へのリンク

- [端点に評価が存在しないこと](../../../Ytosk/lean/Ytosk/Val.lean#L189)
- [三行行列への埋め込みと像](../../lean/Inverse.lean#L1109)
- [像の特徴付け](../../lean/Inverse/Correspondence.lean#L182)
