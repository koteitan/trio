[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# kag-prefix

写しの枠で `a` と `s − V` の成分は押さえられる（`KAG2P`）

状態: ⬜ 未証明

## 補題

写しの枠 `(a, Lv, cv)` と段 `u`（`T2VRAK` が与えるもの）で、`f = shf V V′` とする:

1. 先頭部分の場合（`V`・`V′`・`a`・`u`・`f(a)` が標準形で、`u ≤ V ≤ a`、`V < V′`、`V′ = V + W` の場合）以外で: `a` の段 `u` の成分 `d` はすべて、`d ≤ Ω_{f(a)}`、または `f(a)` の段 `u` の成分 `d′` で `d ≤ d′`
2. `cv = ψ_s(y)`、`V < s` のとき: `g ∈ compsAN V u n (s − V)` はすべて、`g ≤ Ω_s`、または `g ≤ spArg(a, 0, ΣLv)`、または、ある `d ∈ compsAN V u m (a − V)` で `g ≤ d`

Lean: `KAG2P`, `kag2_first_of_prefix`, `kAG2_of_P` (`V3KAG2Prefix.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 第 1 欄は、先頭部分の場合は証明済み（`kag2_first_of_prefix`）。それ以外では、項だけの主張は偽（項の大きさ 8〜9。`tmp/claude/kag2_term.py`・`kag2_prefix.py`）。`../v-dom` と同じく、行列から来る `V`・`V′`・`a` の関係が要る。
- 86 集合で失敗 0 と測定されている。未証明。
