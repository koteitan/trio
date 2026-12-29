[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/order.md) | [Chinese (Traditional)](../zh-Hant/order.md) | [English](../en/order.md) | [Japanese](../ja/order.md) | [Korean](../ko/order.md)

# 順序の一致

[主定理一覧](../../README-ja.md#主定理)

$`M,N\in\mathcal M`$ および $`X,Y\in\mathcal P`$ に対して、

```math
M\lt _{\mathrm{lex}}N\iff E(M)\lt E(N),\qquad
X\lt Y\iff F(X)\lt _{\mathrm{lex}}F(Y).
```

## 証明

### 辞書順の小さい行列に到達できること

$`M\lt _{\mathrm{lex}}N`$ とする。$`N`$ からの展開に関する整礎帰納法を使う。

- $`M=\varnothing`$ ならば、$`N\ne\varnothing`$ である。コピー数 $`1`$ の展開で末尾を一列ずつ落とせば、有限回で $`M`$ に到達する。
- $`M\ne\varnothing`$ ならば、トリオ数列の辞書順に関する共終性により、$`M\leq_{\mathrm{lex}}N[n]`$ となる $`n`$ がある。
  - $`M=N[n]`$ ならば、一手で到達する。
  - $`M\lt _{\mathrm{lex}}N[n]`$ ならば、帰納法の仮定により $`N[n]\to^+M`$ となる。先頭に $`N\to N[n]`$ を付ける。

ここで使う共終性は、列を辞書順で比較したときの性質であり、$`E`$ の単調性を前提にしない。

### 評価による順序の保存

得られた経路 $`N\to^+M`$ の各一手に[下降性](complete.md)を使うと、$`E(M)\lt E(N)`$ となる。
逆に $`E(M)\lt E(N)`$ とする。$`M=N`$ ならば値が等しく、$`N\lt _{\mathrm{lex}}M`$ ならば先ほどの結果により $`E(N)\lt E(M)`$ となる。いずれも矛盾するので、辞書順の三分律から $`M\lt _{\mathrm{lex}}N`$ である。

特に $`E(M)=E(N)`$ ならば $`M=N`$ である。この一意性は $`F`$ を使わずに得た。
最後に [探索の正しさ](graph.md) から $`E(F(X))=X`$ と $`E(F(Y))=Y`$ を代入すると、項から行列への主張も従う。

## lean へのリンク

- [辞書順から展開経路を構成](../../../Ytosk/lean/Ytosk/V3Order.lean#L155)
- [評価の狭義単調性と一意性](../../lean/Inverse.lean#L308)
- [翻訳と辞書順](../../lean/Inverse/Correspondence.lean#L85)
