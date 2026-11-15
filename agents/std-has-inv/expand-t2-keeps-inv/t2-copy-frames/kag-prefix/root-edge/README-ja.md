[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# root-edge

上げの場合: `v_M(r) + ψ_w(Y)` で失われる `v_M(r)` の加数のうち `ε_0` 以上のものの成分は押さえられる。`w` が `0` でも `v_M(r)` でもないとき（`RootEdgeWB`）

状態: 🚨 未証明

## 補題

型 `t = 2` の歩で `q = P_0(x) ≠ r` とする（このとき `x` は `q` の bump 子で、`M[n]` では写しの根 `r + L` が `q` へ上がる）。`V = v_M(r)`、

`V′ = V + W`、`W = ω^(1 + Σ M での q の bump の項のうち x より前のもの) = ψ_w(Y)`（`V′ = qnS M ρ r L q`。これは `v_N(q) = v_N(r + L)` である）

とする。`u` を写しの枠の段（`T2VRAK` が与えるもの。`u ≤ V`）とする。`w ≠ 0`、`w ≠ V`、`u ≤ w` なら、`V` の加数 `s` で、`V′` の加数でなく、`ε_0 = ψ_0(Ω_1)` より小さくないものについて、`s` の段 `u` の成分 `g` はすべて、

`g ≤ Ω_{V′}`、または `V′` の段 `u` の成分 `d` で `g ≤ d`。

Lean: `RootEdgeWB`, `KAEdgeB`, `t2VRAK_KAG2P_of_WB3` (`V3ACpVSmall.lean`)、`RootEdgeW`, `t2VRAK_KAEdge_of_W` (`V3ACpVEdgeW.lean`)、`KAEdge` (`V3ACpVKA.lean`)。名前空間 `Ytosk.ACpV`。`qnS` (`V3T2SeedQNL.lean`)。最上位の定理の形では `T2AtV3 (fun M ρ => T2VRAK (fun _ _ _ _ _ u => RootEdgeWB M ρ u) M)`。

（`KAEdge V V′ u` の選択肢は 3 つ: `g ≤ Ω_{V′}`。`V′` の最後の加数の添字が `V`。`s` が `V′` の最後の加数より小さく、`g` が `V′` の成分以下。`w ≠ V` のもとでは 2 つ目はなく、失われる加数は `s < W` を満たす。）

## ツリー

子はない。この補題は葉である。

## ポイント

- これから、すべての写しの枠で `KAEdge V V′ u` が出る（`rootEdgeW_of_B`・`t2VRAK_KAEdge_of_W`、緑）。そこから `KAG2P` の第 1 欄が出る（`../README-ja.md`）。未証明。
- 出てくる値は、その歩の評価 `ρ` での `M` の値である（`M` は `Inv3V3` を持つ）。`M[n]` と `M[n − 1]` は段 `u` を通してだけ入る。
- 途中で証明したこと（すべて緑）:
  - すべての写しの枠で `v_P(r) = v_M(r)`（`vP_eq_ctx`、`../root-edge-n2`）
  - `v_N(r + L)` は `v_M(r) + 1`、または `q ≠ r` のとき `qnS M ρ r L q`（`vx_shape_ctx`。`vx_eq`・`vq_eq_gexp`・`qnS_vxs` から）。`v_M(r) + 1` では何も失われない（`kAEdge_of_prefix`）
  - `w = 0`（`kAEdge_add_psi0`）: 失われる加数は `ψ_0(b)`、`b < Y`。段 `0` の成分は `b` 以下で `Y` より小さく、`Y` は `W` の成分（`comps_below_psi0`、`V3VAncInd.lean`）。`Y` の上界は要らない
  - `w = V`（`kAEdge_add_self`）: 2 つ目の選択肢。`ka_aux` の中では、`V` の成分は `W` の添字の成分になる
  - `w < u`（`kAEdge_add_high`）: 失われる加数は `ψ_w(Y)` より小さく、段 `u` の成分を持たない（`comps_below_high`、`V3VAncPos.lean`）
  - `ε_0` より小さい失われる加数（`kAEdge_of_B`・`comps_small`）: `ψ_0(b)`（`b < Ω_1`）で、成分は `b` 以下、`b < Ω_1 ≤ Ω_{V′}`
- `M` だけで、段 `0` で、最初の 2 つの選択肢だけの形（`KAEdge2`: `g ≤ Ω_{V′}`、または `w = V`。これはすべての段の `KAEdge` を含む）を測った: `measure_edge_m.py`、結果は下。歩を `w` で分けた表:
  - `w = 0`: 0 でない成分を持つ失われる加数はまれで、そこでは `g ≤ Ω_{V′}` が成り立った
  - `w = V`: `g ≤ Ω_{V′}` だけでは 37 個の歩で破れる（すべて `graftM36`）。だから段 `0` では選択肢 `w = V` が要る
  - `0 < w < V`: この残りの場合。測ったすべての歩で `g ≤ Ω_{V′}` が成り立った
  - `w > V`: 見ていない
- 写しの枠の段では、測ったすべての場合で `g ≤ Ω_{V′}` だけで成り立った（`../../v-dom/measure_res_small.log`: 30 集合で、0 でない成分を持つ失われる加数 35,265 個。`../probe_edge.py`）。段 `0` ではそうでない（上の 37 個の歩）。
- `w` が何か: `W = ω^X`、`X = 1 + Σ bump の項`。`W` の添字は `0`、または `q` の bump 子の子 `k` の `v`（`bumpX_index`、`V3VAncPos.lean`）。`w = V` の例: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)(4,1,0)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)`（標準形）。`r = 9`、`q = 10`。`k = 12` は `r` と行 1 が同じ、行 1 の親が同じ `0`、上げ先が同じ `4` なので、`v(12) = v(9)` で、`qnS = Ω_V`。
- `0 < w < V` の場合の道（試していない）: (1) `vAnc_of_vAnc_index`（`V3VAncPos.lean`）で、辺の主張を `VAnc r k`（`v(r)` の成分を `Ω_{v(k)}` と `v(k)` の成分で押さえる）に帰着する。一般には、辺の主張が成り立つところで `VAnc m j*` が破れうる（`Ytosk/desc.md` の「VAncJ」）。(2) `g ≤ Ω_{V′}` を直接示す: `k` は守られていない（`T2GuardVal`、`V3ExpT2W.lean` から、守られていない `k` は `v(k) ≤ v(r)`）ので、`W = ψ_{v(k)}(…)` は `V` の加数のうち自分より小さいものだけを吸収する。
- すべての列での行 1 の 1 段の形（`VAncStep`）は、接ぎ木の標準形の、上げの辺で偽（`Ytosk/desc.md` の「T2VAncStep は偽」）。ここの辺は `r → q` で、`q` の行 2 は 1。
- この残りの、Lean にある前の形（ファイルに書いてあるとおり、これを含むか、これから出る）: 写しの枠での `KAEdge`（`V3ACpVKA.lean`）、`M` の上の `RootEdgeM`（段 `0`、選択肢 2 つ）と `RootEdgeMU`（段 `u`）（`V3ACpVEdgeM.lean`）。
