[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-kids

C2 の場合: `M[n]` での `r` の数える子の値（`C2Kids6`）

状態: 🚨 未証明

## 補題

C2 の場合、`n ≥ 2`、`Good3` を満たす `N = M[n]` の付値 `σ`、`CL M r = Lc0 ++ [c0]`、形 `C2Len1 M q c0` でないとき:

1. `c0 − 1` が `c0` へ上げるなら、すべての `d ∈ Lc0` で `o_N(d) = o_M(d)` — **証明済み**（`c2Kids6_field1_upg`）
2. `c0` が `M` で数える子を持ち、`o_N(c0) = ψ_s(y)`、`y ≠ 0` なら、`o_M(c0) = ψ_s(yM)` で `y ≤ yM` — 未証明

未証明の主張は第 2 欄だけ: `C2Kids7`。`hK6_of_K7` が `T2AtV3 (fun M ρ => C2Kids7 M ρ)` から `translation_order_res30` の仮定 `hK6` を導く。

Lean: `C2Kids6`, `T2C2Kids6` (`V3C2Kids6.lean`), `C2Len1` (`V3C2Shape2.lean`), `depS_C2_gen`; `C2Kids7`, `T2C2Kids7`, `depS_C2_untopped`, `no_next_upg_child_e2`, `c2Kids6_field1_upg`, `c2Kids6_of7`, `hK6_of_K7` (`V3AQSC2KidsF1.lean`、名前空間 `Ytosk.AQS`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 第 1 欄は両方の場合で証明済み。`c0 − 1` が `c0` へ上げない場合: `depS_C2_gen`（変わる呼び出しの閉包は `q の部分木 ∪ {順位 ≥ rk(o, r)} ∪ {c0 以降の列}` に収まる）。上げる場合（`V3AQSC2KidsF1.lean`、緑、公理は `propext`・`Classical.choice`・`Quot.sound`）: `c0` は upgrade の行き先で数える子だから topped でない。よって最後の子 `s1` があり、`s1` は bump の子でない。`c0` の行 2 は 1 なので、`c0` の子は直前の列からの upgrade の行き先にならない（`no_next_upg_child_e2`: `upg i = i + 1` の行き先は `P_1 = P_0 = m` で `m` の行 2 が 0）。よって閉包は `q の部分木 ∪ {順位 ≥ rk(o, r)} ∪ {s1 以降の列} ∪ {(o, c0)}` に収まり（`depS_C2_untopped`）、`r` の数える子 `d < c0` の `(o, d)` はその外にある。
- `depS_C2_untopped` は `upg M (c0 − 1) = some c0` を使わない。使うのは「`c0` が topped でない、`s1` は `s1 − 1` からの upgrade の行き先でない」だけである。`v(c0)` も閉包の外にあることが出る: `c0` が topped でなく行 2 が 1 なら `v_N(c0) = v_M(c0)`。
- 86 集合には、上げる場合の第 1 欄の実例がない: C2 の枠 2,462 個（`probes/c2_frames.json`、`tmp/codex/seedfo_C2_shapes_20261104` から集めた相異なる行列）のうち `upg(c0 − 1) = c0` は 2 個で、どちらも形 `C2Len1` である（`probes/f1_upg.py`）。この場合の第 1 欄の「86 集合で失敗 0」は中身のない測定だった。
- 標準形の実例は存在する。`probes/gen_up.py` が記録済みの枠から作る（`B = q のブロック ++ 乱択の尾`、`M′ = P ++ B ++ B ++ q のブロック`、標準形の判定は yaBMS の `bms -s`）: `C2Len1` でない上げる場合の枠が相異なる 72 個（種 11・12、ログ `probes/gen_up_11.log`・`gen_up_12.log`）。144 組（`n = 2, 3`）すべてで: 第 1 欄が成り立つ、`(r, q)` の変わる呼び出しはすべて `s1` 以降の列か `(o, c0)`、`v_N(c0) = v_M(c0)`、`o_N(c0) ≠ o_M(c0)`、第 2 欄が成り立つ。最小の例: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)(4,2,0)(5,3,0)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)(4,2,0)(5,3,0)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)`。
- 記録済みの C2 の枠の構造（`c2_frames.json` の先頭 400 個、`probes/dbg.py`）: `q = (e0(r) + 1, e1(r) + 1, 1)`、`q` へ上げるのは `q − 1` だけ、`x` は `q` の bump の子（`t2_qn_struct`）、`x − 1` は `r` の真の祖先へ上げる。
- 第 2 欄は、経路の長さ 2（`c0 → w1 → q − 1`）の 4 つの枠についての主張。`c0` での引き金の切り替わりで、`../t2-seed-frames/qr-no-switch` と同じ核心である。
- 第 2 欄は 86 集合で失敗 0 と測定されている。未証明。
