[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# sibling-v-le

隣り合う同じ列の兄弟 `u < w` で `v(w) ≤ v(u)`（`HSibColV3`）

状態: ⬜ 未証明

## 補題

標準形 `N ≠ SRO` と付値 `τ`（`Cons`・`Rk`・`Good3`）について: `u < w` が `p` の子で、その間に `p` の子がなく、`col u = col w ≠ bump N p`、両方が `p` の数える子ではなく、`w` が「子を持つ bump の子」を持つとする。このとき `v(w) ≤ v(u)`。

Lean: `HSibColV3`, `SibColU3`, `sibColU_of_3` (`V3SibColLeaf.lean`), `decPSibM_of_sibCol` (`V3SibMerge.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 順序保存の側の未解決の核心の 1 つ。型は「最後の葉の単調性」（最後の列を除く補題 `drop_all_H` の一般化）。
- すべての標準形についての主張である。使うのは `t = 2` の種（`c0` が topped でないときの `decP`、以前の `HCanonHard`）。
- 証明済み: `w` が bump の子を持たない場合と、`w` の bump の子がすべて葉の場合（兄弟の部分木の辞書式の比較 `S1_std` と、`natT` との比較から）。
- 測定: 一般の主張「同じ列の兄弟で `v`・`o` が増えない」は、86 集合で例外 0（1969 万行列。`tmp/claude/measure_sibv.py`）。
- 残っている場合は 6 集合で約 24 万件（`tmp/claude/sibcolu3_shape.py`）。99.6% で、`u` は topped で数える子、`w` は topped で `w − 1` から上げられる。45% で、2 つの部分木は列のリストとして等しく、違いは最後の列の上げだけである。
- うまくいかなかった道: (1) `S1` を長さの帰納法で値に移すと循環する。(2) 「同じ形の部分木は同じ値」は偽。最後の列の上げは次の列で決まる。(3) 展開で運ぶ道（`tmp/claude/sibcol_exp.py`）: 写しの中の組は `M[n − 1]` の組の写しだが、写しより前の組は約 28% で値が変わる。これも値の変化の伝わりである。
