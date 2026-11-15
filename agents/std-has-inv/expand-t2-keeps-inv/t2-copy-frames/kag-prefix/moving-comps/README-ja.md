[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# moving-comps

`s − a` の動く位置の成分は押さえられる（`KG3`）

状態: 🚨 未証明

## 補題

写しの枠 `(a, Lv, cv)` と段 `u`（`T2VRAK` が与えるもの）で、`cv = ψ_s(y)`、`V < s` のとき:

- `a ≤ s` なら: `g ∈ compsAN V u n (s − a)` はすべて、`g ≤ Ω_s`、または `g ≤ spArg(a, 0, ΣLv)`、または、ある `d ∈ compsAN V u m (a − V)` で `g ≤ d`
- そうでなければ: `g ∈ compsAN V u n (s − V)` のすべてについて同じこと

`compsAN V u n t` は、`t` の段 `u` の成分のうち、`V` より大きい添字の下だけにあるもの（`σ` が動かす位置）。`s = v_P(c)`（`c` は `i` の数える子）、`a = v_P(i)`。

Lean: `KG3`, `kG2_of_kG3`, `kG3_of_kG2`, `compsAN_add` (`V3ACpVKG.lean`、名前空間 `Ytosk.ACpV`)。最上位の定理の形では `T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => KG3 V a Lv cv u) M)`。

## ツリー

子はない。この補題は葉である。

## ポイント

- これから `KAG2P` の第 2 欄 `KG2` が出る（`kG2_of_kG3`、緑）。逆に `KG2` からこれが出る（`kG3_of_kG2`）: 第 2 欄を、`a ≤ s` のとき `s − a` の動く成分だけに限ったものである。未証明。
- 帰着は項についての主張である: 標準形の `V ≤ a ≤ s` で `s − V = (a − V) + (s − a)`（`add_sub_cancel'`・`sub_add_dist`）。和の動く成分は、2 つの項のどちらかの動く成分である（`compsAN_add`）。`a − V` の動く成分は、第 3 の選択肢で `d = g` としたもの。
- `KG3` は `KG2` を限ったものなので、`KAG2` の前の測定がそのまま当てはまる: 86 集合で失敗 0（`tmp/claude/kag2_20261106.log`、`tmp/claude/t2vrak86_20261106.log`、2026-11-06）。
- 15 集合・各 1,500 行列での測定（`../probe_ka.py`、`../probe_ka_cap.log`）。`s − V` の動く成分 `g` ごとに: 3,256 個はそのまま `a − V` の動く成分。7,231 個は `≤ Ω_s`。134 個は `≤ spArg(a, 0, ΣLv)` が要る。第 3 の選択肢が `g ≠ d` で要ることはない。
- `a − V` のものでない動く成分がある枠はどれも、`P_1(c) = i`、`c` の行 2 が 1、`c` に上げがない。このとき `s = a + W` で、`s − a = W = ω^(1 + c の bump の項)`。だから未証明の部分は、子 `c` の bump の加数 `W` の動く成分についての主張である: `W = ψ_w(y′)` とすると、`y′`、その動く成分、`w − V` の動く成分。`w` は `c` の bump 子の子の `v` で、`y′` の高い部分はその列の `o` の引数から来る。
- 試していない道: `Cons P`（`c` での等式 `vRhs`）から `s = add a W` を出し、残りを行列の言葉で `W` についての主張にする。`W = 1` なら動く成分はない。
- 第 3 の選択肢のない前の形（`KAG`）は偽: 接ぎ木の集合で 2,643 件破れる（`tmp/claude/measure_kag2.py`、`V3T2VRAK2.lean`）。
