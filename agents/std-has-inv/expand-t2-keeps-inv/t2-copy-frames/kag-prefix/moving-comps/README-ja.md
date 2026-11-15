[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# moving-comps

`s − V` の動く位置の成分は押さえられる（`KG2`、第 2 欄そのまま）

状態: 🚨 未証明

## 補題

写しの枠 `(a, Lv, cv)` と段 `u`（`T2VRAK` が与えるもの）で、`cv = ψ_s(y)`、`V < s` のとき、`g ∈ compsAN V u n (s − V)` はすべて、`g ≤ Ω_s`、または `g ≤ spArg(a, 0, ΣLv)`、または、ある `d ∈ compsAN V u m (a − V)` で `g ≤ d`。

`compsAN V u n t` は、`t` の段 `u` の成分のうち、`V` より大きい添字の下だけにあるもの（`σ` が動かす位置）。`s = v_P(c)`（`c` は `i` の数える子）、`a = v_P(i)`。

Lean: `KG2` (`V3ACpVKA.lean`、名前空間 `Ytosk.ACpV`)。`KAG2P` と `KAG2`（`V3T2VRAK2.lean`）の第 2 欄である。最上位の定理の形では `T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => KG2 V a Lv cv u) M)`。

## ツリー

子はない。この補題は葉である。

## ポイント

- 未証明。この担当は狭めていない。第 1 欄から分けただけである。
- 15 集合・各 1,500 行列での測定（`../probe_ka.py`、`../probe_ka_cap.log`）。`s − V` の動く成分 `g` ごとに: 3,256 個はそのまま `a − V` の動く成分。7,231 個は `≤ Ω_s`。134 個は `≤ spArg(a, 0, ΣLv)` が要る。第 3 の選択肢が `g ≠ d` で要ることはない。
- `a − V` のものでない動く成分がある枠はどれも、`P_1(c) = i`、`c` の行 2 が 1、`c` に上げがない。このとき `s = a + W`、`W = ω^(1 + c の bump の項)` で、`s − V = (a − V) + W`（`sub_add_dist`、`V3Subst.lean`）。だから未証明の部分は、子 `c` の bump の加数 `W` の動く成分についての主張である。
- 試していない道: `Cons P` から `s = add a W` を出し、`compsAN V u n ((a − V) + W)` を、`a − V` の残る部分（第 3 の選択肢、そのまま）と `W` に分け、`W` だけの残りを立てる。
- 第 3 の選択肢のない前の形（`KAG`）は偽: 接ぎ木の集合で 2,643 件破れる（`tmp/claude/measure_kag2.py`、`V3T2VRAK2.lean`）。
