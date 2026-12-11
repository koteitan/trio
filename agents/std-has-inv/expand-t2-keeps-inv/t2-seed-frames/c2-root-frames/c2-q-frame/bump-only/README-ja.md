[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-only

すべての標準形: 子が親の行 1 に届く bump の子は、親のただ 1 つの子（`BumpOnly`）

状態: ✅ 証明済み（2026-12-11）

## 補題

標準形 `M`（すべての一歩の文脈で、`T2AtV3`）で: `b` が `w` の子で `col(b) = bump(w)`、`c` が `b` の子で `e1(w) ≤ e1(c)` なら、`children(w) = [b]`。

Lean: `BumpOnly`（`V3C2Take.lean`、名前空間 `Ytosk.AC2`）。`SRO` でないすべての標準形について `bumpOnly_std` として証明した。`hBO_holds` が `translation_order_res65`・`translation_surj_res75` の仮定 `hBO` を外し、`translation_order_res66`・`translation_surj_res76` になる（`V3C2BumpOnlyStd.lean`。公理は `propext`・`Classical.choice`・`Quot.sound`）。

## ツリー

子はない。この補題は葉である。

## ポイント

- なぜ要るか（2026-11-20）: C2 の場合で `c₀` が topped のとき、`c₀` から `q` までの `r` の子は bump の区画の兄弟の鎖をなす。鎖は `decP` の C1 の補題（`decPShape2_C2`）、列（`col_eq_q_C2`）、`P_1 = r`（`par1_r_C2`）、行（`sib_rows_C2`）と区画の子がただ 1 つであること（`sibChain_of_single`）から組み立てる。bump の子の子がただ 1 つであることは `SibDec` と `BumpLeaf` から出る（`block_kid_single`）。bump の子が区画のただ 1 つの子であることがこの補題（`sibSingleW_of_bumpOnly`）。[c2-chain-path](../c2-chain-path/README-ja.md) を見よ。
- 不変条件 `BumpLeaf`（`V3InvPsi.lean`）を強めたもの。`BumpLeaf` は同じ前件から、`b` が `w` の最後の子であること（と、`c` が行 2 が `0` の葉で `b` の最後の子であること）を結論する。
- 測った（`../c2-chain-path/probe_bumponly.py`、`../c2-chain-path/probe_bumponly.log`）: `std_b` の 20,000 個、低い領域の 20,000 個、兄弟を複製した 2 つの族（196,645 個と 150,051 個）で 245,493 件、例外 0。
- **証明（2026-12-11、`bumpOnly_std`）。** 兄弟の部分木の順序は、すべての標準形について既に証明されていた: `S1_std`（`V3S1Std.lean`。`S1` は `V3PDef.lean`: 隣の兄弟の部分木は、列の並びとして辞書式で増えない）。（11/20 の引き継ぎに「この順序はどの不変条件にもない」と書いたのは誤りだった。）これを使う:
  - `BumpLeaf` から `b` は `w` の最後の子。`b` のすぐ前に `w` の子 `a` があるとする。
  - `w` の子はすべて bump の子（`all_bump_of_last`。`SibDec`・`Z1C`・`BumpE2` から）なので、`col(a) = col(b)`。
  - `b` の最初の子 `b + 1` は `e1(b + 1) ≥ e1(c) ≥ e1(w)`（`b` の子に `SibDec`）。
  - `a`、`b` に `S1`: 最初の列が等しいので、`a` の部分木には 2 列目がある（なければ真の接頭辞で小さい）。それは `a` の子 `a + 1` で、`col(b + 1) ≤ col(a + 1)`。よって `e1(a + 1) ≥ e1(w)`。
  - `w`、`a`、`a + 1` に `BumpLeaf` を使うと `a` が `w` の最後の子になり、矛盾。
