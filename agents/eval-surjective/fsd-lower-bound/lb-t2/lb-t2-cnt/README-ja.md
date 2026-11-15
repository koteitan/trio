[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2-cnt

`x` が `q = P_0(x)` の数える子のときの `HCntRoot2`

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

類 cnt（`ClsCnt A`）: 最後の列 `x` は親 `q = P_0(x)` の bump の子でなく、`x` へ上げる列がない。このとき `x` は `q` の数える子（`clsCnt_counted`）。

`HCntRoot2Cnt` は、`WfCofC3.HCntRoot2` の `lastTy A = 2` の後ろに仮定 `ClsCnt A` を足したもの: 標準形（`≠ SRO`、`≠ []`）で型 2、類 cnt の `A`、`N = A[k + 2]`、最後の根 `Rt` について

`fsD(o_A(Rt), k) ≤ o_N(Rt)`。

`hCntRoot2Cnt_of` は `HCntRoot2Cnt` を `HDropV3`・`HFrameV3`・`T2BelowAtV3U2`（型 2 のすべての `StepCtx3` で）・すべての標準形の `Inv3V3` から証明する。`hCntRoot2Cnt_res` は最上位の定理の 17 個の順序の残りから証明する。

Lean: `ALbC.ClsCnt`, `ALbC.HCntRoot2Cnt`, `ALbC.hCntRoot2Cnt_of`, `ALbC.t2_engine_cnt`, `ALbC.clsCnt_of_not`, `ALbC.clsCnt_counted`, `ALbC.HCntRoot2Rest`, `ALbC.hCntRoot2_of_classes` (`V3ALbCMain.lean`); `ALbC.seed_r_value_cnt`, `ALbC.base_cnt` (`V3ALbCBase.lean`); `ALbC.seqS`, `ALbC.seqS_lb`, `ALbC.fsD_add_w_le`, `ALbC.fsD_base_lt`, `ALbC.app_le_of_lt_ge` (`V3ALbCTerm.lean`); `ALbC.hCntRoot2Cnt_res` (`V3ALbCWire.lean`)

## ツリー

子はない。この補題は葉である。

依存（子ではない）: [std-has-inv](../../../../std-has-inv/README-ja.md) — すべての標準形の `Inv3V3`。直接には [frame-holds](../../../../std-has-inv/frame-holds/README-ja.md)（`HFrameV3`）、[drop-keeps-inv](../../../../std-has-inv/drop-keeps-inv/README-ja.md)（`HDropV3`）、[t2-below](../../../../std-has-inv/expand-t2-keeps-inv/t2-below/README-ja.md)（`T2BelowAtV3U2`）

## ポイント

- このディレクトリに残りの作業はない。4 つの Lean ファイルはすべて緑（`leanman check`、終了コード 0）で、`hCntRoot2Cnt_of`・`hCntRoot2Cnt_res` の `#print axioms` は `propext`・`Classical.choice`・`Quot.sound`。
- 類。`tmp/claude/t2base.py` の決め方: `col x = bump q` なら bump、そうでなく `upg(x − 1) = x` なら upg、それ以外が cnt。Lean の `ClsCnt A` は、`x = A.length − 1` として `(∀ q, par A 0 x = some q → col A x ≠ bump A q) ∧ (∀ i, upg A i ≠ some x)`。`clsCnt_of_not`: 「bump でなく、`upg A (x − 1) ≠ some x`」なら `ClsCnt A`（最後の列への上げは `x − 1` からに限る。`upg_spec`）。`hCntRoot2_of_classes`: `HCntRoot2Cnt` と `HCntRoot2Rest`（「bump または `upg A (x − 1) = some x`」の場合の主張）から `WfCofC3.HCntRoot2`。類は空でない: `(0,0,0)(1,1,1)`（`V3ALbCMain.lean` の `example`）。
- 類 cnt では `q = r = P_2(x)`。Lean では `t2_qn_struct`（`V3InvT2.lean`）が「`q ≠ r` なら `col x = bump q`」を証明している。測定（`probe_cnt.py`、100 MB 未満の 79 集合、各 6,000 行列まで。ログ `probe_cnt_79sets_cap6000.log`）: cnt 56,941、bump 37,511、upg 9,186。cnt と upg ではすべて `q = r`、bump ではすべて `q ≠ r`。
- 「`q = r` で `x` への上げがない」場合は 10 月のファイルの「主の場合」。そのまま使った: `V3T2M.lean`（`t2_off`・`depS_iff_depX`・`children_N2`・`counted_N2`・`topped_N2`・`upg_N2_pre`）、`V3T2S.lean`（`upg_N2_xm1`）、`V3T2D.lean`（`hOS_t1X`・`dv_shapeX`・`dep_anc_xG`）。`x` より前の枠は `N` と `A` で同じで、`o(x)` に届く呼び出しの外では値も同じ。
- エンジン: `lb_engine_gen` がこの類に合う。`t2_engine_cnt` は範囲 `X = x`、`Bo = {r}`、`v` の基なし、`ρN = σ` で使う。貼り合わせた値は全列で `σ` と一致する。`(v, x)` は依存の集合に入らない（`depX_rk`）。`engine-on-call-set` のエンジンは要らなかった。
- 基 `(o, r)` の古い値: `o_A(r) = ψ_V(B + Ω_{v(x)})`、`V = v(r)`、`v(x) = V + ω`、`B` は `x` より前の `r` の状態で、`B` の加数はみな `≥ Ω_{v(x)}`（`qr_M_side`・`v_x_qr`）。よって `fsD(o_A(r), k) = ψ_V(B + Ω_{fsD(V+ω, k)})`。
- 偽の形: `fsD(V + ω, k) = V + k`。和 `V + ω` は `add` で、`V` の有限の尾を吸う。測定での最小の例: `(0,0,0)(1,1,1)(1,1,0)(2,2,1)`（`V = 1`、`v(x) = ω`）。56,941 件中 4,672 件。成り立ち、使っているのは `fsD(V + ω, k) ≤ V + k`（`fsD_add_w_le`）。
- 基 `(o, r)` の新しい値: `o_{A[n]}(r) = ψ_V(Z_{n−2})`、`Z_0 = step_V(B, V + 1, W_1)`、`Z_{k+1} = step_V(B, V + 1, σ(Z_k))`、`σ = σ_{V, V+1}`、`W_1` は `A.take x` から（`seed_r_value_cnt`。既存の `o_r_level_qrV3` から `n` の帰納法で）。
- 通らなかった道: 既存の閉じた形 `seqZ_form`（`Z_k = B + ψ_{V+k+1}(σ^k W_1)`、`seed_r_value_qrV3`）は `¬ B < W_1`（`QRRel.w1`）を使い、これは未証明の補題 `qr-no-switch` から出している（`qr_w1_of`）。下界にはそれが要らない: `seqS_lb` は段 0 の引き金の有無によらず `B + Ω_{V+k+1} ≤ Z_k` を証明する。`B < W_1` なら `Z_0 = H(V + 1, W_1) ≥ W_1 > B` で、`Z_0` の加数はみな `≥ ψ_{V+1}(W_1)` なので `B + Ω_{V+1} ≤ Z_0`（`app_le_of_lt_ge`）。段 0 より上では引き金が必ず立ち、`y ≤ H(s, y)`（`le_H`）と `σ` の単調性で 1 段進む。
- `base_cnt`: すべての `k` で狭義に `fsD(o_A(r), k) < o_{A[k+2]}(r)`（`k = 0` も含む）。また `o_A(r) = ψ_V(X)`、`X ≠ 0` は後続でない。仮定: `A` の `Inv3W`・`StepCtx3` と、すべての `A[m]`（`m ≥ 1`）の `Good3`。下界には順序の側の残りを使わない。
- 基での上界: `T2BelowResXU2`（`T2BelowAtV3U2`）の第 2 欄。すべての種 `p` で `o_N(p) ◁ o_M(p)`、`q = r` のとき種は `r`（`T2Seed`）。使うのは第 1 成分（`o_N(r) < o_M(r)`）だけ。
- 測定（`probe_cnt.py`、79 集合、`n = 2, 3, 4`、170,823 件、どれも例外 0）: `B + Ω_{V+n−1} ≤ arg o_N(r)`（欄 `J`）、「`B` が新しい引数の先頭部分で、その後ろに加数が 1 つ」（欄 `B-prefix`、閉じた形）、`r` での狭義の下界と狭義の上界、最後の根での下界。
- `HCntRoot2` の仮定 `SuccAt a b tA` と「後ろの列に行 0 が 0 のものがない」は、この類では使わない。
- ほかの類で使えるもの: `fsD_add_w_le`・`fsD_base_lt`（`v(x)` の後続の点 `ω`）、`app_le_of_lt_ge`、`hCntRoot2_of_classes`。
