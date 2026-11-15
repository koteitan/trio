[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# eval-order-preserving

`B < A` ならば `eval(B) < eval(A)`

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

標準形 `A ≠ SRO` と標準形 `B ≠ []` で `B < A`（行列の辞書式順序、`TRIO.seqlex B A`）のとき、`eval(A)`・`eval(B)` は標準形で、`eval(B) < eval(A)`。

`translation_order_res30` は、これを順序保存の残り 17 個から証明している。

Lean: `translation_order_res30` (`V3KAG2Prefix.lean`), `order_pres`, `reach_of_seqlex` (`V3Order.lean`), `Desc3` (`V3Top.lean`)

## ツリー

子はない。この補題は葉である。

依存（子ではない）: [std-has-inv](../std-has-inv/README-ja.md)

## ポイント

- この補題そのものに未証明の部分はない。未証明の仮定はすべて `../std-has-inv` の葉である。
- 証明のつながり: `../std-has-inv` の帰納法から `Desc3`（`eval(M)` は標準形で、`eval(M[n]) < eval(M)`）が出る。`reach_of_seqlex` は、`B < A` なら `B` が `A` から展開の歩で届くことを示す。`order_pres` がこの 2 つを合わせる。
- 項の順序は、標準形の項の上の辞書式順序 `lt`。整礎である（`wf_OT`、証明済み）。
