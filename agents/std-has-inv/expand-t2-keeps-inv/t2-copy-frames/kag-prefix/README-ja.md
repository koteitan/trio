[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# kag-prefix

写しの枠で `s − V` の動く位置の成分は押さえられる（`KG2`。`KG3` から）。`KAG2P` の第 1 欄は要らない（2026-11-19）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

写しの枠 `(a, Lv, cv)` と段 `u`（`T2VRAK` が与えるもの）で、`f = shf V V′` とする:

1. 先頭部分の場合（`V`・`V′`・`a`・`u`・`f(a)` が標準形で、`u ≤ V ≤ a`、`V < V′`、`V′ = V + W` の場合）以外で: `a` の段 `u` の成分 `d` はすべて、`d ≤ Ω_{f(a)}`、または `f(a)` の段 `u` の成分 `d′` で `d ≤ d′`
2. `cv = ψ_s(y)`、`V < s` のとき: `g ∈ compsAN V u n (s − V)` はすべて、`g ≤ Ω_s`、または `g ≤ spArg(a, 0, ΣLv)`、または、ある `d ∈ compsAN V u m (a − V)` で `g ≤ d`

Lean（2026-11-19 から）: `KVW`, `qVRAshK_KVW`, `ka_split`, `t2_small_of_framesW`, `hFD_resWG`, `translation_order_res38`, `translation_surj_res48`（`V3TopKA.lean`）。`KG3`, `kG2_of_kG3`（`V3ACpVKG.lean`）。前の主張: `KAG2P`, `kag2_first_of_prefix`, `kAG2_of_P` (`V3KAG2Prefix.lean`)。帰着: `t2VRAK_KAG2P_of_WC3`, `RootEdgeWC` (`V3ACpVEdgeC.lean`)、`t2VRAK_KAG2P_of_WB3`, `RootEdgeWB` (`V3ACpVSmall.lean`)、`t2VRAK_KAG2P_of_W3`, `t2VRAK_KAEdge_of_W`, `RootEdgeW` (`V3ACpVEdgeW.lean`)、`t2VRAK_KAG2P_of_M3`, `t2VRAK_KAEdgeOff`, `vP_eq_ctx` (`V3ACpVEdgeOff.lean`)、`t2VRAK_KAG2P_of_M`, `t2VRAK_KAEdge_of_M`, `vx_shape_ctx`, `RootEdgeM`, `KAEdgeOff` (`V3ACpVEdgeM.lean`)、`t2VRAK_KAG2P_of_edge3`, `kG2_of_kG3`, `KG3` (`V3ACpVKG.lean`)、`t2VRAK_KAG2P_of_edge`, `ka_of_edge`, `ka_aux`, `KAEdge`, `KG2` (`V3ACpVKA.lean`)。名前空間 `Ytosk.ACpV`。

## ツリー

- ✅ [root-edge](root-edge/README-ja.md) — 主張 `RootEdgeWC` は要らない（2026-11-19。kag-prefix を見よ）
- ✅ [root-edge-n2](root-edge-n2/README-ja.md) — すべての写しの枠で `v_P(r) = v_M(r)`。だから `v_P(r) ≠ v_M(r)` の枠での根の辺の主張は成り立つ（`KAEdgeOff`）
- 🚨 [moving-comps](moving-comps/README-ja.md) — `s − a` の動く位置の成分は押さえられる（`KG3`）

## ポイント

- **第 1 欄は要らない（2026-11-19、codex の作業 17。ここで確かめた。`V3TopKA.lean`、公理 `propext`、`Classical.choice`、`Quot.sound`）。** `KA` を読むのは 1 か所、写しの運びの case B（`s − V` の動かない位置の成分 `g` で、`P` の `QVRAt` から `a` の成分 `d` で `g ≤ d`）だけ。そこは `FDRootW`（`FDInW` の第 2 欄、[fd-inputs](../fd-shift/fd-inputs/README-ja.md)）で閉じる: `g ≤ B + Ω_s` なら弱い選択肢が成り立つ。そうでなければ、`g` より上の `a` の成分が `f(a)` で押さえられるか、`g` より上の `V` の成分がすべて押さえられる。そして `ka_split`（仮定なし）は、`d` が `V` の成分か `f(a)` で押さえられることを言う（`KAEdge` なしの `ka_aux`）。運び `qVRAshK_KVW` は `KVW = FDInW ∧ KG2` を取る。`hFD_resWG` は `KG2` だけを要る（前から `hFD` は第 2 欄だけを読んでいた）。最上位の定理 `translation_order_res38`・`translation_surj_res48` は `T2VRAK KAG2P` の代わりに `T2VRAK KG3`（[moving-comps](moving-comps/README-ja.md)）を取るので、子 `root-edge` は要らない。主張 `KAG2P` と下の帰着は記録として残す。
- **証明済み（`t2VRAK_KAG2P_of_WC3`、緑、公理は `propext`・`Classical.choice`・`Quot.sound`）**: `translation_order_res30` の仮定 `hAGP` は、その型のまま、2 つの残り `RootEdgeWC`・`KG3`（未証明の子）から出る。`KAEdgeOff` は証明済み（`t2VRAK_KAEdgeOff`）。途中の形: `t2VRAK_KAG2P_of_WB3`（`RootEdgeWB` と `KG3` から）、`t2VRAK_KAG2P_of_W3`（`RootEdgeW` と `KG3` から）、`t2VRAK_KAG2P_of_M3`（`RootEdgeM` と `KG3` から）、`t2VRAK_KAG2P_of_M`（`RootEdgeM`・`KAEdgeOff`・`KG3` から）、 `t2VRAK_KAG2P_of_edge3`（写しの枠での `KAEdge` と `KG3` から）、`t2VRAK_KAG2P_of_edge`（`KAEdge` と、そのままの第 2 欄 `KG2` から）。
- `KAEdge V V′ u`（根の辺の主張）: `V` の加数 `q` で `V′` の加数でないものについて、`q` の段 `u` の成分 `g` はすべて、`Ω_{V′}` 以下。または `V′` の最後の加数が `ψ_V(y)`。または `q` が `V′` の最後の加数より小さく、`g` が `V′` の段 `u` の成分以下。すべての写しの枠で、`RootEdgeWC` から出る（`rootEdgeWB_of_C`・`rootEdgeW_of_B`・`t2VRAK_KAEdge_of_W`）: 足した加数 `ψ_w(Y)` が `w = 0`、`w = V`、`w < u`、`u = w` の場合、`ε_0` より小さい失われる加数、`w` の加数でもある失われる加数は証明済み。
- 行列から来る関係の Lean での形: すべての写しの枠で `V = v_P(r) = v_M(r)`（`vP_eq_ctx`）。`V′ = v_N(r + L)` は `V + 1`、または `q = P_0(x) ≠ r` のとき `qnS M ρ r L q = V + ω^(1 + Σ M での q の bump の項のうち x より前のもの)`（`vx_shape_ctx`）。第 1 欄はすべての写しの枠で出る（先頭部分の場合も含む）。先頭部分の場合 `KAEdge` は自明に成り立つ（`kAEdge_of_prefix`）。
- 欄を使う場所: `qVRAshK_KVRA3`（`V3T2VRAK3.lean`）だけ。`t2VRAK_KAG2_of_P` と `t2VRAK_KVRA3_of` を通る。第 1 欄（`hKA`）は、`s − V` の動かない位置の成分を押さえる `a` の成分 `d` に対して読まれる。第 2 欄（`hKG`）は、`s − V` の動く位置の成分に対して読まれる。どちらも、`cv = ψ_s(y)`、`V < s`、書き換えの条件、`y` の高い部分が 0 でないこと、が分かったあとだけ読まれる。
- 第 1 欄の帰着（`ka_aux`）: `a = Q + (a − V)` で、`Q` の加数は `V` の加数（`sub_split`、標準形の `V ≤ a`）。
  - `a − V` の成分は `σ` で運ばれる。`kag_prefix_aux` の帰納法による（`σ t` についての主張と `f(a)` についての主張を同時に示す）。
  - `Q` の加数 `q` の成分: `q` が `V′` の加数なら、`f(a) = V′ + (a − V)` に残る。`q` は `a − V` の先頭以上だから（`mem_summands_add_of_ge`）。そうでなければ `KAEdge` から次の 3 つのどれかが出る: `g ≤ Ω_{V′} ≤ Ω_{f(a)}`。または `V′` の最後の加数 `W` が `ψ_V(y)` で、このとき `q ≤ V < Ω_V ≤ W` なので `W` は `f(a)` に残り、`g` は `W` の添字 `V` の成分である。または `q < W` で `g` が `V′` の成分 `d` 以下で、このとき `V′` の加数はどれも `W` 以上、`W > q`、`q` は `a − V` の先頭以上なので、`V′` 全体が `f(a)` に残る。
- `KAEdge` は `V = v_P(r)`、`V′ = v_N(r + L)`、`u` だけの主張である。列 `i`、枠、`a` は出てこない。
- 第 2 欄の帰着（`kG2_of_kG3`）: 標準形の `V ≤ a ≤ s` で `s − V = (a − V) + (s − a)`。`a − V` の動く成分は第 3 の選択肢で `d = g` としたものなので、残るのは `s − a` の動く成分だけ。`KG3` は `KG2` を限ったものである（`kG3_of_kG2`）。
- 15 集合・各 1,500 行列の標本での測定（`probe_ka.py`、`probe_ka_cap.log`）:
  - 第 1 欄: 成分 87,671 個は `≤ Ω_{f(a)}`。`Ω_{f(a)}` を超える 2,052 個はすべて、そのまま `f(a)` の成分である。先頭部分の場合以外では、そのすべて（168 個）が `a − V` から来ていて、`Q` から来るものはない。
  - 第 2 欄: 動く成分 3,256 個はそのまま `a − V` の動く成分。7,231 個は `≤ Ω_s`。134 個は `≤ spArg(a, 0, ΣLv)` が要る。第 3 の選択肢が `g ≠ d` で要ることはない。`a − V` の外に動く成分がある枠はどれも、`P_1(c) = i`、`c` の行 2 が 1、`c` に上げがない（だから `s = v_P(c) = a + ω^(1 + bump の項)`）。
- 写しの枠での測定（`../v-dom/measure_res.py`。`../v-dom/README-ja.md` に挙げた 3 回の実行: `t = 2` の行列 162,884 個、（枠, 段）の組 1,047,725 個、86 集合）: 先頭部分の場合以外の第 1 欄、根の辺の主張 `KAEdge`、形 `V = v_M(r)`・`V′ = add V (last V′)` のどれも失敗 0。第 2 欄: `KAG2` は 2026-11-06 に 86 集合で失敗 0 と測定されている（`tmp/claude/kag2_20261106.log`、`tmp/claude/t2vrak86_20261106.log`）。
- 項だけの主張は、先頭部分の場合以外では偽（項の大きさ 8〜9。`tmp/claude/kag2_term.py`・`kag2_prefix.py`）。
- このディレクトリの測定: `probe_ka.py`（2 つの欄）、`probe_edge.py`・`probe_edge2.py`（枠での根の辺の主張）。`root-edge` の中: `measure_edge_m.py`（`M` だけで）、`measure_edge_w.py`（枠の段での残り）、`probe_w.py`。枠と集合の読み込みは `../v-dom/common.py`。
