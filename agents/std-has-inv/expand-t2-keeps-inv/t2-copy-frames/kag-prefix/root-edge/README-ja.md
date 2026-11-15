[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# root-edge

上げの場合、`M` だけで: `v_M(r) + ω^(…)` で失われる `v_M(r)` の加数の成分は和の `Ω` 以下、または足した加数の添字が `v_M(r)`（`RootEdgeM`）

状態: 🚨 未証明

## 補題

型 `t = 2` の歩で `q = P_0(x) ≠ r` とする（このとき `x` は `q` の bump 子で、`M[n]` では写しの根 `r + L` が `q` へ上がる）。`V = v_M(r)`、

`V′ = V + ω^(1 + Σ M での q の bump の項のうち x より前のもの)`（`qnS M ρ r L q`。これは `v_N(q) = v_N(r + L)` である）

とする。`V` の加数 `s` で `V′` の加数でないものについて、`s` の段 `0` の成分 `g` はすべて、`g ≤ Ω_{V′}`、または `V′` の最後の加数がある `y` で `ψ_V(y)`。

Lean: `RootEdgeM`, `RootEdgeMU`, `KAEdge`, `t2VRAK_KAEdge_of_M`, `t2VRAK_KAEdge_of_MU` (`V3ACpVEdgeM.lean`、`V3ACpVKA.lean`、名前空間 `Ytosk.ACpV`)、`qnS` (`V3T2SeedQNL.lean`)。最上位の定理の形では `T2AtV3 (fun M ρ => RootEdgeM M ρ)`。

帰着には弱い形で足りる: 同じ主張を、段 `0` でなく写しの枠の段 `u` でとったもの（`RootEdgeMU M ρ u`。最上位の定理の形では `T2AtV3 (fun M ρ => T2VRAK (fun _ _ _ _ _ u => RootEdgeMU M ρ u) M)`。`t2VRAK_KAG2P_of_MU3` が使う）。

## ツリー

子はない。この補題は葉である。

## ポイント

- これから、すべての写しの枠で `KAEdge V V′ u` が出る（`t2VRAK_KAEdge_of_M` と、証明済みの `../root-edge-n2`。緑）。そこから `KAG2P` の第 1 欄が出る（`../README-ja.md`）。未証明。
- `M` とその歩の評価 `ρ` だけの主張である。`M[n]`、`M[n − 1]`、写しの枠、段は出てこない。`M` は `Inv3V3` を持つ（`StepCtx3`）ので、不変条件の欄が、主張の行列そのもので使える。
- 枠の形からの帰着（`t2VRAK_KAEdge_of_M`）。`V = v_P(r) = v_M(r)` のとき:
  - `vx_shape_ctx`（`vx_eq`、`V3ExpT2X.lean` から）: `V′ = v_N(r + L)` は `v_M(r) + 1`、または `q ≠ r` で `r + L` が `q` へ上がり `V′ = v_M(r) + last(v_N(q))`。
  - 前の場合、`V` は `V′` の先頭部分（`add_one_eq_app`、`kAEdge_of_prefix`）。
  - あとの場合、`v_N(q) = qnS M ρ r L q`（`vq_eq_gexp`、`V3ExpT2BD.lean`）で、`V + last(qnS) = qnS`（`qnS_vxs`）。
  - 段 `0` での主張からすべての段での主張が出る（`comps_sub_z`）。
- 2 つの選択肢を、枠の形でそれぞれ単独で測った。どちらも単独で、すべての場合に成り立った:
  - `g ≤ Ω_{V′}`（`../probe_edge.py`、`../probe_edge_cap.log`、18 集合・各 3,000 行列）: （根, 写しの枠の段）の組 40,143 個。失われる加数に 0 でない成分があるもの 6,171 個。失敗 0。
  - 形（`../probe_edge2.py`、`../probe_edge2_cap.log`、16 集合・各 2,500 行列）: 失われる加数に 0 でない成分がある組 1,276 個すべてで、`V′` の最後の加数の添字は `V`。そのうち 447 個では、成分が `Ω_V` を超え、その最後の加数も超える。
- 形の選択肢は、中身がどこにあるかを示す。`W = ω^(1 + Σ bump の項)` の添字は `0`、または `q` の bump 子の子 `k` の `v`（最大の bump の項の先頭）。0 でない成分を失う測定例では、この `v(k)` は `v(r)` に等しい。例: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)(4,1,0)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)`。`r = 9`、`q = 10`。`k = 12` は `r` と行 1 が同じ、行 1 の親が同じ、上げ先が同じなので `v(12) = v(9)`。
- 試していない道: `W` の添字 `w` で分ける。`w = 0` で `W = ψ_0(X)`、`X < ε_0` のとき: 失われる加数は `ψ_0(y′)`（`y′ < X`）で、成分は `ε_0` 未満だから `Ω_{V′}` 以下（項だけの議論）。`w = v(k)` のとき: `k` は守られていないか守られている（`T2GuardVal`、`V3ExpT2W.lean` から、守られていなければ `v(k) ≤ v(r)`）。`v(k) = v(r)` を示すか、0 でない成分を持つものが失われないことを示す。
- すべての列での行 1 の 1 段の形（`VAncStep`）は、接ぎ木の標準形の、上げの辺で偽（`Ytosk/desc.md` の「T2VAncStep は偽」）。ここの辺は `r → q` で、`q` の行 2 は 1。こういう辺の Lean の材料は `V3VAncInd.lean`・`V3VAncPos.lean`（`vAnc_of_vAnc_index`）。
- `M` の上での Lean の形そのものの測定: `measure_edge_m.py`。結果は下。
