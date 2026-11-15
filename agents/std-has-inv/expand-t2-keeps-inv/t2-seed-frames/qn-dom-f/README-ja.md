[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-dom-f

qn の場合: `s′ = v_N(q)` の成分は押さえられる（`T2SeedQNDomF`）

状態: 🚨 未証明

## 補題

qn の場合: `P_0(x) = q ≠ r`、`CL M r = Lc ++ [q]`、`Lc ≠ []`。`V = v(r)`、`B = t2B V ρ Lc`（`q` の前の状態）、`s′ = qnS M ρ r L q`（`q` の新しい `v`）とする。`¬ V < u` となる段 `u` と、`s′` の段 `u` の成分 `g` について:

`g = 0`、または `g ≤ B`、または `g ≤ Ω_{s′}`、または `B` の段 `u` の成分 `d` で `g ≤ d`、または `V` の段 `u` の成分 `d` で `g ≤ d`。

Lean: `T2SeedQNDomF` (`V3QNDomF.lean`), `t2SeedQNDom_ofF`

## ツリー

子はない。この補題は葉である。

## ポイント

- 失敗 0 と測定されている。未証明。
- `../../t2-copy-frames/vra-qn-dom` と合わせると `T2SeedQNDom` の全体が出る（`t2SeedQNDom_ofF`）。
- 古い `T2SeedQNDom` の第 1 欄は偽だった。反例は、展開した集合の `t = 2` の伸ばしにだけ現れ、基本の集合には現れなかった。この補題を変えるときは、そこでも測る。
