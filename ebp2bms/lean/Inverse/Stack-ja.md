[← Back](../README.md) | [Chinese (Simplified)](Stack-zh-Hans.md) | [Chinese (Traditional)](Stack-zh-Hant.md) | [English](Stack.md) | [Japanese](Stack-ja.md) | [Korean](Stack-ko.md)

# psi_0(W_w + w) 以下の逆写像

[証明と実行例](Stack.lean) | [区間の逆写像](Cut.lean) | [行列の連結](Blocks.lean) | [以前の区間](README-ja.md)

`Ytosk.Inverse.Stack.segment.convert` は、`psi_0(W_w + w)` 以下の可算標準項を、
辞書順で `(000)(111)(100)(200)` 以下の標準行列に変換する。両端を含む。
`(100)` は1列 `(1,0,0)` の略。評価には [Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean) を使う。
この区間では `Desc3` も `EvalCof` も仮定しない。

## 使い方

```lean
import Inverse.Stack
open Ytosk.Inverse.Stack Googology.Notation.ExBuchholz

#eval segment.run? (.psi .nil (.cons Term.tw .nil Term.tw))
-- some [(0, 0, 0), (1, 1, 1), (1, 0, 0), (2, 0, 0)]
```

`run_iff` は、出力が `some M` になる必要十分条件を与える。
行列が SRO 未満の標準行列で上端以下にあり、入力項がその行列の値であること。
区間外や非標準の項には `none` を返す。探索の上限は不要。
`extends_interval` と `extends_blocks` により、以前の区間で得た結果は変わらない。

## googology-lean の変換写像の性質

| 性質 | 対応する標準行列の区間へ (`goals`) | 全3行行列へ (`goalsAll`) |
|---|---|---|
| 1回の展開の保存 | 反例あり | 反例あり |
| 展開との可換性 | 反例あり | 反例あり |
| 単射性 | 証明済み | 証明済み |
| 全射性 | 証明済み | 反例あり。SRO に原像がない |
| 共終性 | 証明済み | 証明済み |
| 階数保存 | 証明済み | 証明済み |

共終性とは、変換後の行列を1回展開した先に、元の項を1回展開して変換し、
そこから行列を有限回展開すれば届くこと。0回でもよい。
1回の展開の保存には、`psi_0(W_w)[0] = w` が反例になる。対応する行列間では最短2手かかる。

## 上端までの証明

`L(k)` を `(000)(111)` の後ろに `(100)` を k 列並べた行列とする。
`v` は Ytosk の評価、`M[n]` はコピー数 n での展開を表す。

```text
S = (000)(111)(100)(200)
v(S) = psi_0(W_w + w)
S[n] = L(n)
v(L(k)) = psi_0(W_w + k)
v(L(k+1)[n]) = v(L(k)) * n
```

最後の式では、展開すると `L(k)` が n 個並ぶ。n が 0 なら空行列になる。
`Tree.join` はゼロ列を境に行列をつなぎ、そこから先の展開でも値の降下と共終性を示す。
これを k に関する帰納法で使ったのが `line_tree`。
`Cut.convert` は、目的の値以上になる最初の展開を選んで進む。値が真に下がるので停止する。

## SRO 未満全体で残る条件

`rank_inverse_iff_above` により、全域で階数を保つ逆写像が全単射になるための必要十分条件は
`Above`。対象は SRO 未満の標準行列のうち、辞書順で S より大きく、末尾がゼロ列でない行列 M。
その値が標準項で、任意の自然数 k に対して次を満たす n が存在することが未証明。

```text
n >= k + 2
v(M)[k] <= v(M[n]) < v(M)
```

ここで `v(M)[k]` は項の基本列の第 k 項。
