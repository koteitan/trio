[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# root-edge

`V` の加数で `V′` の加数でないものは、段 `u` の成分が `Ω_{V′}` 以下（`KAEdge`）

状態: 🚨 未証明

## 補題

写しの枠と段 `u`（`T2VRAK` が与えるもの）で、`V = v_P(r)`、`V′ = v_N(r + L)` とする。`V` の加数 `q` で `V′` の加数でないものについて、`q` の段 `u` の成分 `g` はすべて `g ≤ Ω_{V′}`。

Lean: `KAEdge` (`V3ACpVKA.lean`、名前空間 `Ytosk.ACpV`)。最上位の定理の形では `T2AtV3 (fun M _ => T2VRAK (fun V V' _ _ _ u => KAEdge V V' u) M)`。

## ツリー

子はない。この補題は葉である。

## ポイント

- これから `KAG2P` の第 1 欄が出る（`../README-ja.md`、`ka_of_edge`）。未証明。
- 列 `i` も枠も出てこない。それらは段 `u`（ある写しの枠の段で `u ≤ V`）を通してだけ入る。
- `V` が `V′` の加数の先頭部分なら自明に成り立つ（`kAEdge_of_prefix`）。`vx_eq`（`V3ExpT2X.lean`）により、`V′ = v_M(r) + 1`、または `r + L` が `q = P_0(x) ≠ r` へ上がるとき `V′ = add (v_M(r)) (last (v_N(q)))`。だから `V = v_M(r)` なら残るのは上げの場合だけ: `V` の失われる加数は `W = last(v_N(q))` より小さいもので、`V′ = v_N(q)`。
- `V = v_M(r)` は `n ≥ 3` で証明済み（`vr_N`）。`n = 2` では `v_P(r) ≤ v_M(r)` だけが証明済み（`vr_take_le`）。標本ではいつも等しかった（`../probe_edge.py`、根 23,221 個）。
- 前の残り `T2VAncUse`（`V3FDCopyRoot.lean`）の辺 `r → r + L` を、段 `u` に限り、上界を `Ω_{V′}` だけにしたもの。前の辺の形は接ぎ木の集合で失敗 0 と測定されている（`Ytosk/desc.md`、2026-10-24）。
- 18 集合・各 3,000 行列での測定（`../probe_edge.py`、`../probe_edge_cap.log`）: （根, 段）の組 40,143 個。失われる加数がないもの 24,964 個、失われる加数に 0 でない成分がないもの 9,008 個、0 でない成分があるもの 6,171 個。失敗 0。弱い選択肢（`W` の成分以下、`V′` の成分以下）が要ったことはない。
- Lean の形そのものの測定: `../../v-dom/measure_res.py`。実行が終わったら結果を下に書く。
