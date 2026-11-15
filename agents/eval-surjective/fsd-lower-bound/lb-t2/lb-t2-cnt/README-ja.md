[← Back](../README-ja.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2-cnt

`x` が `q = P_0(x)` の数える子のときの `HCntRoot2`

Status: 🚨 未証明

## Lemma

類 cnt: 最後の列 `x` は `q = P_0(x)` の bump の子でなく、`x` へ上げる列がない（このとき `x` は `q` の数える子）。主張: `HCntRoot2` の `A` がこの類のとき、`N = A[k + 2]` で `fsD(o_A(Rt), k) ≤ o_N(Rt)`。

基の呼び出しは `(o, q)`。そこで関係（`fsD(古, k) ≤ 新 ≤ 古`、`k = 0` では狭義）が成り立ち、`(o, q)` より上の呼び出しは枠の変わらない 1 本の鎖をなす。

Lean: `ALbC.seqS`・`ALbC.seqS_lb`・`ALbC.fsD_base_lt`（`V3ALbCTerm.lean`）、`ALbC.seed_r_value_cnt`・`ALbC.base_cnt`（`V3ALbCBase.lean`）。エンジンの段と類の定理は作業中（`V3ALbCMain.lean`）

## Tree

子はない。この補題は葉。

## Points

- `tmp/claude/t2base.py` の類の決め方: `col x = bump q` なら bump、そうでなく `upg(x − 1) = x` なら upg、それ以外が cnt。測定（`probe_cnt.py`、std_a と graftA、各 6,000 行列まで）: cnt 2,155、bump 1,330、upg 103。cnt と upg ではいつも `q = r`、bump ではいつも `q ≠ r`。Lean では `t2_qn_struct`（`V3InvT2.lean`）が「`q ≠ r` なら `col x = bump q`」を証明しているので、類 cnt では `q = r = P_2(x)`。
- Lean で使う類の述語（これで 3 つの類が全体を覆う）: `∀ q, par A 0 x = some q → col A x ≠ bump A q` と `∀ i, upg A i ≠ some x`。
- 「`q = r` で `x` への上げがない」場合は 10 月のファイルの「主の場合」: `V3T2M.lean`（`t2_off`・`depS_iff_depX`・`children_N2`・`counted_N2`・`CL_N2`・`topped_N2`・`upg_N2_pre`）、`V3T2S.lean`（`upg_N2_xm1`）、`V3T2D.lean`（`hOS_t1X`・`dv_shapeX`・`dep_anc_xG`）。`x` より前の枠は `N` と `A` で同じで、`o(x)` に届く呼び出しの外では値も同じ。
- 基 `(o, r)` の古い値: `o_A(r) = ψ_V(B + Ω_{V+ω})`、`V = v(r)`、`B` は `x` より前の `r` の状態で、`B` の加数はみな `≥ Ω_{V+ω}`（`qr_M_side`・`v_x_qr`）。よって `fsD(o_A(r), k) = ψ_V(B + Ω_{fsD(V+ω, k)})` で、`fsD(V + ω, k) ≤ V + k`（`fsD_add_w_le`。`add` が `V` の有限の尾を吸うことがあり、`V + k` との等号は成り立たない: 測定で 2,155 件中 155 件）。
- 基 `(o, r)` の新しい値: `o_{A[n]}(r) = ψ_V(Z_{n−2})`、`Z_0 = step_V(B, V + 1, W_1)`、`Z_{k+1} = step_V(B, V + 1, σ(Z_k))`、`σ = σ_{V, V+1}`（`seed_r_value_cnt`。既存の漸化式 `o_r_level_qrV3` から）。既存の閉じた形 `seqZ_form`（`Z_k = B + ψ_{V+k+1}(σ^k W_1)`）は `¬ B < W_1`（`QRRel.w1`）を使い、これは未証明の補題 `qr-no-switch` に依存する。ここでは要らない: `seqS_lb` は段 0 の引き金の有無によらず `B + Ω_{V+k+1} ≤ Z_k` を証明する（`B < W_1` なら `Z_0 = H(V + 1, W_1) > B` で、その加数はみな `≥ ψ_{V+1}(W_1)`。段 0 より上では引き金が必ず立ち、`y ≤ H(s, y)`）。
- `base_cnt`（証明済み、`V3ALbCBase.lean`）: すべての `k` で狭義に `fsD(o_A(r), k) < o_{A[k+2]}(r)`。また `o_A(r) = ψ_V(X)`、`X ≠ 0` は後続でない。仮定: `A` の `Inv3W`・`StepCtx3` と、すべての `A[m]`（`m ≥ 1`）の `Good3`。
- 測定（`probe_cnt.py`、同じ集合、`n = 2, 3, 4`、6,465 件、どれも例外 0）: `B + Ω_{V+n−1} ≤ arg o_N(r)`、閉じた形「`B` が新しい引数の先頭部分」、`r` での狭義の下界と狭義の上界、最後の根での下界。
- 基での上界: `T2BelowResXU2`（`T2BelowAtV3U2`、未証明の補題 `t2-below`）の第 2 欄。種 `p` で `o_N(p) ◁ o_M(p)`、`q = r` のとき種は `r`（`T2Seed`）。
