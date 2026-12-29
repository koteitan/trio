[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# Ytosk の逆写像で共終性を証明した範囲

[全域での問題](../README-ja.md) | [区間の証明](Cofinal.lean) | [実行例](Examples.lean) | [上端の倍数](Multiples.lean) | [残る条件](Remaining.lean)

`H = psi_0(W_w)` と書く。`W_w` は添字が `w` の大文字のオメガ。
`0 <= a <= H` の全可算標準項について、`Interval.convert` は探索の上限を指定せずに計算できる。
`Desc3` と `EvalCof` を仮定しない。評価関係は [Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean) をそのまま使う。

`Interval.image` による像は、3行目がすべてゼロの標準行列と、上端 `(0,0,0)(1,1,1)` を合わせた集合。
空行列も含む。標準行列なら、第2列の第3成分がゼロかどうかだけで2行の範囲を判定できる。
列が足りない場合はゼロと読む（`std2_test`）。

| 性質 | この区間から上記の像への写像 |
|---|---|
| 定義 | 計算可能。評価関係との同値は `spec` |
| 1回の展開の保存 | 反例あり |
| 展開との可換性 | 反例あり |
| 単射性 | `injective` |
| 全射性 | `onto` |
| 共終性 | `cofinal`、`full_cofinal` |
| 階数保存 | `rank`、`full_rank`、`rank_val` |

`Interval.goals` と `Interval.goalsAll` は googology-lean の `TransGoals`。
後者の行き先は `bmsAllL 2` の全行列なので、全射性には反例がある。

## 計算

```lean
import Inverse.Cofinal
open Ytosk.Inverse.Interval Googology.Notation.ExBuchholz

#eval run? Term.tw
-- some [(0, 0, 0), (1, 0, 0)]
#eval run? (.cons .nil Term.tW Term.tw)
-- some [(0, 0, 0), (1, 1, 0), (0, 0, 0), (1, 0, 0)]
```

`run?` は項の標準性と範囲を判定し、範囲外や非標準なら `none` を返す。
`run_iff` が出力の必要十分条件を与える。
従来の Lean 版 `search` も、この区間では十分な有限の予算で同じ答えを返す（`search_iff`）。
Python 版の接頭辞を使う探索の停止性は別の問題として残る。

## 共終性の二つの向き

- `eval_cof` は、行列の値より小さい任意の標準項 `t` に対し、値が `t` 以上になる展開があることを示す。これで逆写像の各段でコピー数を選べる。
- `cofinal` は、変換後の行列を1回展開した先に、元の項を1回展開してから変換し、行列を有限回展開して届くことを示す。0回でもよい。

証明では、異なるコピー数で長さが異なる場合、展開の値も異なることを使う。
このため、それらの値を自然数で添字付けすると、添字は上に有界にならない（`large_index`）。
一方、`H[0] = w` には行列側で最短2手かかる。
`k >= 1` なら `H[k]` は上端をコピー数 `k+1` で展開した行列に対応する（`high_match`）。

## 3行全体の残り

`P = (0,0,0)(1,1,1)(1,0,0)` の値は `psi_0(W_w + 1)`。
コピー数 `n` での展開値は `H * n` で、Ytosk の基本列の第 `n` 項と一致する（`Multiples.exact_fs`）。

`Remaining.full_inverse_iff` により、SRO 未満全体で階数を保つ逆写像の全単射性まで示すには、
次の条件 `Bounds` が必要十分。**この条件の一般証明は未完**。

対象は SRO 未満で長さ3以上、第2列が `(1,1,1)`、末尾がゼロ列でない標準行列のうち `P` 以外。
各行列 `M` の値 `v(M)` が標準項であり、すべての自然数 `k` に対して次を満たすコピー数 `n` があればよい。
ここで `v(M)[k]` は Ytosk の基本列を表す。

```text
n >= k + 2
v(M)[k] <= v(expand M n) < v(M)
```

コピー数を増やすと古い展開は新しい展開の接頭辞になる。
この関係と BM4 の整礎帰納法から、全コピー数での降下が従う。
