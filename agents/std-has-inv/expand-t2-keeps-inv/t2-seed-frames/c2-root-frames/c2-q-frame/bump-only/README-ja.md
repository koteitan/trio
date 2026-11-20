[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-only

すべての標準形: 子が親の行 1 に届く bump の子は、親のただ 1 つの子（`BumpOnly`）

状態: 🚨 未証明

## 補題

標準形 `M`（すべての一歩の文脈で、`T2AtV3`）で: `b` が `w` の子で `col(b) = bump(w)`、`c` が `b` の子で `e1(w) ≤ e1(c)` なら、`children(w) = [b]`。

Lean: `BumpOnly`（`V3C2Take.lean`、名前空間 `Ytosk.AC2`）。最上位の定理 `translation_order_res65`・`translation_surj_res75`（`V3C2Take.lean`）の仮定 `hBO`。

## ツリー

子はない。この補題は葉である。

## ポイント

- なぜ要るか（2026-11-20）: C2 の場合で `c₀` が topped のとき、`c₀` から `q` までの `r` の子は bump の区画の兄弟の鎖をなす。鎖は `decP` の C1 の補題（`decPShape2_C2`）、列（`col_eq_q_C2`）、`P_1 = r`（`par1_r_C2`）、行（`sib_rows_C2`）と区画の子がただ 1 つであること（`sibChain_of_single`）から組み立てる。bump の子の子がただ 1 つであることは `SibDec` と `BumpLeaf` から出る（`block_kid_single`）。bump の子が区画のただ 1 つの子であることがこの補題（`sibSingleW_of_bumpOnly`）。[c2-chain-path](../c2-chain-path/README-ja.md) を見よ。
- 不変条件 `BumpLeaf`（`V3InvPsi.lean`）を強めたもの。`BumpLeaf` は同じ前件から、`b` が `w` の最後の子であること（と、`c` が行 2 が `0` の葉で `b` の最後の子であること）を結論する。
- 測った（`../c2-chain-path/probe_bumponly.py`、`../c2-chain-path/probe_bumponly.log`）: `std_b` の 20,000 個、低い領域の 20,000 個、兄弟を複製した 2 つの族（196,645 個と 150,051 個）で 245,493 件、例外 0。
- 筋: `BumpLeaf` は構造の不変条件 `SInvX` の欄で、すべての標準形について展開の帰納法で証明されている（`sInvXJ_std`）。`BumpOnly` をそこに足すか、兄弟の部分木の順序（隣の兄弟の部分木は辞書式で増えない。1,343,788 組で例外 0、`../c2-chain-path/probe_sibsub.py`）から出す: `w` の前の子 `b₀` は bump の子で、その部分木は `b` の部分木より下になる。試していない。
