[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# kag-prefix

写しの枠で `a` と `s − V` の成分は押さえられる（`KAG2P`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

写しの枠 `(a, Lv, cv)` と段 `u`（`T2VRAK` が与えるもの）で、`f = shf V V′` とする:

1. 先頭部分の場合（`V`・`V′`・`a`・`u`・`f(a)` が標準形で、`u ≤ V ≤ a`、`V < V′`、`V′ = V + W` の場合）以外で: `a` の段 `u` の成分 `d` はすべて、`d ≤ Ω_{f(a)}`、または `f(a)` の段 `u` の成分 `d′` で `d ≤ d′`
2. `cv = ψ_s(y)`、`V < s` のとき: `g ∈ compsAN V u n (s − V)` はすべて、`g ≤ Ω_s`、または `g ≤ spArg(a, 0, ΣLv)`、または、ある `d ∈ compsAN V u m (a − V)` で `g ≤ d`

Lean: `KAG2P`, `kag2_first_of_prefix`, `kAG2_of_P` (`V3KAG2Prefix.lean`)。帰着: `t2VRAK_KAG2P_of_edge3` (`V3ACpVKG.lean`)、`t2VRAK_KAG2P_of_edge`, `ka_of_edge`, `ka_aux`, `KAEdge`, `KG2` (`V3ACpVKA.lean`)、`kG2_of_kG3`, `KG3` (`V3ACpVKG.lean`)。名前空間 `Ytosk.ACpV`。

## ツリー

- 🚨 [root-edge](root-edge/README-ja.md) — `V′` で失われる `V` の加数の成分は `Ω_{V′}` 以下、または `V′` の最後の加数の添字が `V`（`KAEdge`）
- 🚨 [moving-comps](moving-comps/README-ja.md) — `s − a` の動く位置の成分は押さえられる（`KG3`）

## ポイント

- **証明済み（`t2VRAK_KAG2P_of_edge3`、緑、公理は `propext`・`Classical.choice`・`Quot.sound`）**: `translation_order_res30` の仮定 `hAGP` は、その型のまま、写しの枠での `KAEdge` と `KG3` から出る（`t2VRAK_KAG2P_of_edge`: `KAEdge` と、そのままの第 2 欄 `KG2` から）。第 1 欄はすべての写しの枠で出る（先頭部分の場合も含む）。先頭部分の場合 `KAEdge` は自明に成り立つ（`kAEdge_of_prefix`）。
- 欄を使う場所: `qVRAshK_KVRA3`（`V3T2VRAK3.lean`）だけ。`t2VRAK_KAG2_of_P` と `t2VRAK_KVRA3_of` を通る。第 1 欄（`hKA`）は、`s − V` の動かない位置の成分を押さえる `a` の成分 `d` に対して読まれる。第 2 欄（`hKG`）は、`s − V` の動く位置の成分に対して読まれる。どちらも、`cv = ψ_s(y)`、`V < s`、書き換えの条件、`y` の高い部分が 0 でないこと、が分かったあとだけ読まれる。
- 第 1 欄の帰着（`ka_aux`）: `a = Q + (a − V)` で、`Q` の加数は `V` の加数（`sub_split`、標準形の `V ≤ a`）。
  - `a − V` の成分は `σ` で運ばれる。`kag_prefix_aux` の帰納法による（`σ t` についての主張と `f(a)` についての主張を同時に示す）。
  - `Q` の加数 `q` の成分: `q` が `V′` の加数なら、`f(a) = V′ + (a − V)` に残る。`q` は `a − V` の先頭以上だから（`mem_summands_add_of_ge`）。そうでなければ `KAEdge` から、`g ≤ Ω_{V′} ≤ Ω_{f(a)}`、または `V′` の最後の加数 `W` が `ψ_V(y)`。あとの場合は `q ≤ V < Ω_V ≤ W` なので `W` は `f(a)` に残り、`g` は `W` の添字 `V` の成分である。
- `KAEdge` は `V = v_P(r)`、`V′ = v_N(r + L)`、`u` だけの主張である。列 `i`、枠、`a` は出てこない。
- 第 2 欄の帰着（`kG2_of_kG3`）: 標準形の `V ≤ a ≤ s` で `s − V = (a − V) + (s − a)`。`a − V` の動く成分は第 3 の選択肢で `d = g` としたものなので、残るのは `s − a` の動く成分だけ。`KG3` は `KG2` を限ったものである（`kG3_of_kG2`）。
- 15 集合・各 1,500 行列の標本での測定（`probe_ka.py`、`probe_ka_cap.log`）:
  - 第 1 欄: 成分 87,671 個は `≤ Ω_{f(a)}`。`Ω_{f(a)}` を超える 2,052 個はすべて、そのまま `f(a)` の成分である。先頭部分の場合以外では、そのすべて（168 個）が `a − V` から来ていて、`Q` から来るものはない。
  - 第 2 欄: 動く成分 3,256 個はそのまま `a − V` の動く成分。7,231 個は `≤ Ω_s`。134 個は `≤ spArg(a, 0, ΣLv)` が要る。第 3 の選択肢が `g ≠ d` で要ることはない。`a − V` の外に動く成分がある枠はどれも、`P_1(c) = i`、`c` の行 2 が 1、`c` に上げがない（だから `s = v_P(c) = a + ω^(1 + bump の項)`）。
- 項だけの主張は、先頭部分の場合以外では偽（項の大きさ 8〜9。`tmp/claude/kag2_term.py`・`kag2_prefix.py`）。
- このディレクトリの測定: `probe_ka.py`（2 つの欄）、`probe_edge.py`（`KAEdge`）。枠と集合の読み込みは `../v-dom/common.py`。`KAEdge` の Lean の形そのものは `../v-dom/measure_res.py` で測る。
