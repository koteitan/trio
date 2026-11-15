[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# step-mono

展開の歩で、最後の列より前の値は増えない: `i < x` で `v_N(i) ≤ v_M(i)`（`StepMonoV3`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明されている）

## 補題

最後の列 `x` が `(0,0,0)` でない歩（`StepCtx3 M ρ rk`）で、`n ≥ 2`、`σ` を `Inv3V3` を持つ `N = M[n]` の付値とする。このとき、すべての `i < x` で `σ.v i ≤ ρ.v i`。

3 つのエンジンの残りから証明されている: `stepMonoV3_all`（`V3ASibMonoAll.lean`）。`HFrameV3`、`T0AbsWU`、`T0SeedsN`、`HQRInputsStepV3`、`HQNInputsV3`、`T2BelowAtV3U2` から。

同じ主張を `Inv3V3` なしで述べたものが `KW.HVMono`（`V3ASibGood.lean`）である: 標準形 `M ≠ SRO` と `n ≥ 1` について、`M` と `M[n]` の付値が標準形（`Cons`・`Good3`・`Rk`）のとき、すべての `i < x` で `v_{M[n]}(i) ≤ v_M(i)`（`M[1] = M.take x`）。これは証明していない。`KW.hSibColV3_of_good_mono` の、`KW.HGood` と並ぶ仮定である。

Lean: `StepMonoV3` (`V3ASibStep.lean`); `stepMonoV3_all` (`V3ASibMonoAll.lean`); `stepMonoV3_t0` (`V3ASibMono0.lean`); `stepMonoV3_t1_qr` (`V3ASibMono1.lean`); `stepMonoV3_t1_qn`, `stepMonoV3_t1` (`V3ASibMonoN.lean`); `stepMonoV3_t2` (`V3ASibMono2.lean`); `stepMono_t2_at` (`V3ASibAt2.lean`); `StepMonoV3S`, `stepMonoV3S_of` (`V3ASibEngines.lean`); `K.StepMonoV3S` (`V3ASibK.lean`); `KW.StepMonoV3S`, `KW.HDropK` (`V3ASibKW.lean`); `KW.HVMono`, `KW.hDropK_of_mono`, `KW.stepMonoK_of_mono` (`V3ASibGood.lean`)

## ツリー

子はない。

依存（子ではない）: [frame-holds](../../../frame-holds/README-ja.md)、[t0-absorb](../../../expand-t0-keeps-inv/t0-absorb/README-ja.md)、[t0-seeds](../../../expand-t0-keeps-inv/t0-seeds/README-ja.md)、[t1-qr-inputs](../../../expand-t1-keeps-inv/t1-qr-inputs/README-ja.md)、[t1-qn-inputs](../../../expand-t1-keeps-inv/t1-qn-inputs/README-ja.md)、[t2-below](../../t2-below/README-ja.md)

## ポイント

- 型: 1 つの歩での、列についての順序保存。`N` と `M` は `x` より前の列が同じで、`x` で `N` の方が小さい。主張は、`x` より前の列の値 `v` が増えないこと。測定では `o` でも同じことが成り立つ。証明して使っているのは `v` だけである。
- 使う場所: `N` の写しより前の組での兄弟の比較（`sib_before_copies`。親を見る）。兄弟の帰納法がエンジンから、出力のほかに必要とするただ 1 つの主張である。任意の不変条件についての定理（`KW.hSibColV3_of_engines`、`V3ASibKW.lean`）では、仮定 `KW.StepMonoV3S X` であり、`M` とその真の接頭辞で兄弟の比較が成り立つ歩だけで問う。落とす補題は、その定理には `n = 1` についての同じ主張（`KW.HDropK X`: `v_{M.take x}(i) ≤ v_M(i)`）としてだけ入る。したがって兄弟の帰納法が値について必要とする事実は 1 つである: 最後の列より前の値は、`M` から `M[n]`（`n ≥ 1`）へ増えない。
- 成り立つ理由。どのエンジンも、最後の列の依存の集合 `DepX M x` の上で `N` の付値と `M` の付値を比べる: 集合の外では値が等しく、集合の上では値が小さくなる。どのエンジンも証明の中でこの事実を持っていて、根の比較だけを返していた。
  - `t = 2`（`stepMonoV3_t2`）: `t2_assembleRootXU` の `hoff`（集合の外で等しい）と `hdl`（集合の上で、`o` でも `v` でも `σ < ρ`）。
  - `t = 0`（`stepMonoV3_t0`）: `N` の値は具体的に書けて（`t0_vals`）、`T0DFU0` が集合の `v` の呼び出しで `σ < ρ` を与える。
  - `t = 1`、`P_0(x) = P_1(x)`（`stepMonoV3_t1_qr`）: 鎖が集合の外での等しさを返し、`QrLocStepV3` が集合の上で `DQC` を与える。
  - `t = 1`、`P_0(x) ≠ P_1(x)`（`stepMonoV3_t1_qn`）: `n` の帰納法（`WfQnA8.t1_chainB`）の中の 3 つの領域: 集合の外では `σ.v g = ρ.v g`。集合の上で悪い呼び出しの閉包の外では `σ.v g = fsD (ρ.v g) ζ < ρ.v g`。閉包の上では `σ.v g ◁ ρ.v g`（`WfQnA3.engine_t1B`）。
- 取り出し方: エンジンの証明の写しに欄を 1 つ足したもの。スクリプトで作った（`V3ASibMono2`: `t2_assembleRootXU`、それを呼ぶ 3 つの補題、`t2_rootV3U`。`V3ASibMono1`: `qr_carrier_stepV3`。`V3ASibMonoN`: `WfQnA8.t1_chainB` とその 6 つの包み。`V3ASibMono0` は直接）。どの場合にも新しい仮定は要らなかった。直した不変条件についてエンジンを述べ直すときには、この欄を結論に残しておくとよい。
- 1 つの歩で、その歩の残りの事実から: `stepMono_t2_at`（`T2BelowAtV3U2 M ρ`）。
- 落とす補題からは出ない: `N` の接頭辞と `M` の接頭辞に沿って、落とす補題が与えるのは共通の下界 `v_{M.take x}(i) ≤ v_N(i)` と `v_{M.take x}(i) ≤ v_M(i)` だけである。
- 今の不変条件では、上の残りは `translation_order_res30` のほかの残りと合わせると全部同時には成り立たない（親と `V3ASibVacuous.lean` を見る）。主張そのものは標準形の値についてのもので、下では `Inv3V3` に触れずに測っている。
- 測定（`../route.py`、`../route_cap3000.log`: 大きな 7 集合を除く 79 集合、各集合で最大 3,000 行列、`n = 2, 3`。評価器が `M`・`M[n − 1]`・`M[n]` に値を返す行列を数える）: すべての `i < x` について `v_N(i) ≤ v_M(i)` と `o_N(i) ≤ o_M(i)`。型 `t = 0` の歩 87,918、`t = 1` の歩 180,306、`t = 2` の歩 119,666。失敗 0。`Inv3V3` が成り立たない担当 QN の行列で（`../qn_check.py`、`../qn_check.log`）: 6 つの歩で失敗 0、`root(N) < root(K)`。
- `KW.HVMono` の測定。`n = 1` も測った（`../stepmono_big.py`。評価器が値を返す行列を数える）。大きな 7 集合を除く 79 集合、各集合で最大 1,000 行列（`../stepmono_small_cap1000.log`）: 68,604 行列。`n = 1`: すべての `i < x` で `v_{M.take x}(i) ≤ v_M(i)`、`o` でも同じ。68,604 行列すべてで成り立つ。`n = 2, 3`: 135,886 の歩（`t = 0` が 30,800、`t = 1` が 62,832、`t = 2` が 42,254）で `v_N(i) ≤ v_M(i)`、`o_N(i) ≤ o_M(i)`、`root(N) < root(M)`。失敗 0。大きな 7 集合、各 1,500 行列（`../stepmono_big_cap1500.log`）: `n = 1` で 10,500 行列、`n = 2, 3` で 20,592 の歩（3,402、11,958、5,232）。失敗 0。同じ実行で、展開のすべての隣り合う同じ列の兄弟の組で `v(w) ≤ v(u)`: 135,886 個の展開の 890,373 組と、20,592 個の展開の 104,581 組。違反 0。
