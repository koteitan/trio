[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2-bump

`x` が `q = P_0(x)` の bump の子のときの `HCntRoot2`

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

類 bump（`ClsBump A`）: 最後の列 `x` は `q = P_0(x)` の bump の子（`∃ q, par A 0 x = some q ∧ col A x = bump A q`）。`HCntRoot2` の `A` がこの類に入るとき、`N = A[k+2]` と最後の根 `Rt` について

`fsD(o_A(Rt), k) ≤ o_N(Rt)`。

標準形の `A` では、この類は場合 `q ≠ r`（`r = P_2(x)` は bad root）で、このとき `P_0(q) = r`。基の呼び出しは `(o, r)`。主張は 2 つの子から証明される: `q` が `r` の最後の数える子である場合（bump-qn）と、そうでない場合（bump-c）。

Lean: `ALbB.ClsBump`, `ALbB.HCntRoot2Bump`, `ALbB.hCntRoot2Bump_of_sub`, `ALbB.hCntRoot2Bump_of` (`V3ALbBMain.lean`); `ALbB.hCntRoot2Bump_of_base`, `ALbB.hCntRoot2Bump_of_baseC` (`V3ALbBC.lean`); `ALbB.hCntRoot2Bump_res` (`V3ALbBWire.lean`); `ALbB.hCntRoot2Bump_of_leaves`, `ALbB.hCntRoot2Bump_leaves_res` (`V3ALbBAll.lean`); `ALbB.hCntRoot2Bump_of_leaves3` (`V3ALbBForm.lean`); `ALbB.hCntRoot2Bump_of_leavesA` (`V3ALbBFlowA.lean`)

## ツリー

- 🟡 [bump-qn](bump-qn/README-ja.md) — `q` が `r` の最後の数える子のときの、類 bump の `HCntRoot2`（`HCntRoot2BumpQn`）
- 🟡 [bump-c](bump-c/README-ja.md) — `q` が `r` の最後の数える子でないときの、類 bump の `HCntRoot2`（`HCntRoot2BumpC`）

## ポイント

- 類の述語: `col x = bump q` なら bump、そうでなく `upg(x − 1) = x` なら upg、それ以外は cnt。これは `tmp/claude/t2base.py` の類で、定義から全体を尽くす。`ALbB.ClsBump` は `ALbC.HCntRoot2Rest`（`V3ALbCMain.lean`）の最初の選言肢なので、`ALbC.hCntRoot2_of_classes` が使える。測定（`p1_forms.py`、`std_a` の 6,000 個まで）: bump 66、upg 74、cnt 787。bump と upg の両方に当たる行列はない。
- Lean では、類 bump は `t = 2` の種の解析の場合 `q ≠ r` である。`t2_qn_struct`（`V3InvT2.lean`）: 標準形の `A` で `q = P_0(x) ≠ r` のとき、`col x = bump q`、`q` は `P_0(q)` の bump の子でない、`P_0(q)` の行 2 は 0、`CL A q = []`。`par0_q_t2`（`V3T2SeedQNV.lean`）: `P_0(q) = r`。逆に `col x = bump q` なら `q ≠ r`（`x` の行 1 は `r` の行 1 より大きい。`hCntRoot2BumpQn_of` で使う）。
- **偽の形: 予定していた基 `(v, q)`・`(o, q)` での関係。** `k ≥ 2`（`n ≥ 4`）では、そこの下界が成り立たない（`p2_chain.py`、`std_a` の 6,000 個まで: `n = 4`・`n = 5` で 66 件中 66 件。`p3_low.py`、4 集合の 6,000 個まで: `n ≤ 5` で 1,044 件中 1,010 件。残りの 34 件はもっと大きい `n` で破れる。そのうち 1 件を `n = 6` で確かめた）。理由: どの `n` でも `v_A(q) = V + ω^(S+1)`、`v_N(q) = V + ω^S` で、一方 `fsD(v_A(q), k) = V + ω^S·k`（`V` への吸収を除く）。前の測定は `n = 2, 3` だけだった。最小の形: `(0,0,0)(1,1,1)(2,1,1)`。ここで `o_N(q) = ψ_ω(Ω_{ω·n})`、`fsD(o_A(q), k) = Ω_{ω·k}`。
- 基は `(o, r)`（`p3_low.py`。`std_a`・`Cprime`・`ext1`・`expP` の 6,000 個まで、`n = 2 … 5`、1,044 件）: そこから上で上下とも成り立つ一番下の呼び出しである。その上の値の変わる呼び出しは、値の変わる依存をちょうど 1 つ持つ。下界の破れる集合の外の値の変わる呼び出しは、ちょうど `(o, r)` の上向きの閉包である。上界は値の変わるすべての呼び出しで成り立つ（呼び出し 43,308 件）。`q` が `P_0(q)` の bump の子である例はない。
- 下位の類。100 MB より小さい 80 集合の 6,000 個までで数えた（`bump-c/p5_cbase.py`）: qn 31,510、C 6,001。qn では下界の破れる集合は `{(v, q), (o, q)}`。C ではさらに、列 `q − 1`（`q` へ上げる）と、`r` の部分木の中でその上にある呼び出しが入る（4 集合の 55 件で、さらに 3〜15 個の呼び出し）。
- 基より上の鎖は 2 つの下位の類で同じで、証明済み（`t2_engine_bump`、`V3ALbBMain.lean`）: `r` より前で `o(r)` に依存する呼び出し（`DepX A r`）がはさみうちを運び、`r` より前のほかの呼び出しは値を変えない。エンジン `ALbE.lb_engine_chain'`（`V3ALbESet.lean`）を、`r + 1` より前の `D = E = DepX A r`、基 `Bo = {r}` で使う。
  - `lb_engine_gen` は合わない: `o(x)` に依存する呼び出しがない（`x` は子のない bump の子）ので、`DepX A x = {(o, x)}`。
  - `N` での `r` より前の枠は `A` の枠: `children_N2g`・`topped_N2g`・`isUpg_topped_take`・`upgN_eq`・`par_gexp_pre`。集合の外の値: `agree_gexp`（`V3ExpT2B.lean`、`DepS A (SR r)` で述べてある。`depX_of_depS_SR`）と、`v(r)` についての `vr_N`。
  - 形（`oShapeD_r`・`vShape_r`、`V3ALbBShape.lean`）: `hOS_t1X`・`dv_shapeX` は最後の列を要るので、接頭辞 `A.take (r + 1)` に当てて移す。`isUpg` は `A` と接頭辞で違いうる（`r` 以後の列が `r` より前の祖先へ上げることがある）が、一方向だけである。`A` の数える子は接頭辞でも数える子（`counted_take`）、列 `≤ r` で `DepX A r ⊆ DepX (A.take (r+1)) r`（`dep_take`）、`A` での形は `DepX A r` の導出を逆にたどって出る。
  - `r` より前で `o(r)` に依存しない呼び出しでは値が変わらず、どの項でも `fsD(t, k) ≤ t`（`fsD_natT_le`）。よって `Rt` での結論に `DepX A r true Rt` は要らない。
  - `hLeaf` は自明: 基の古い値の引数は 0 でない。
- 基の上界: `T2BelowResXU2`（`V3T2BelowNarrow.lean`、`T2BelowAtV3U2` の中身、未証明の補題 `t2-below`）の第 2 群。種の列 `p`（`T2Seed`。`q ≠ r` では種は `P_0(q) = r`）について `Lhd z (σ.o p) (ρ.o p)`。
- `hCntRoot2Bump_of_base`（`V3ALbBC.lean`）: 行列についての任意の述語 `Sub` に対し、`Sub` つきの類 bump の基での関係（`BumpBase Sub`: 狭義の下界と、`o_A(r) = ψ_{v(r)}(X)`、`X ≠ 0`、`X` は後続でない）から、`Sub` つきの類 bump の `HCntRoot2` が出る。仮定: `HDropV3`・`HFrameV3`・`T2BelowAtV3U2`・すべての標準形の `Inv3V3`。
- `hCntRoot2Bump_of_leavesA`（`V3ALbBFlowA.lean`）: 下のツリーの 3 つの未証明の主張（`C1RuleCA`・`C1RuleBA`・`BumpBase SubC2`）と、順序保存の残り `HDropV3`・`HFrameV3`・`T2BelowAtV3U2`・`HSibColV2`・`SeedVFResV3R21`・`T2VRAQNDom`・`T2VRASeedC`・すべての標準形の `Inv3V3` から `HCntRoot2Bump`。`hCntRoot2Bump_leaves_res`（`V3ALbBAll.lean`）: 最上位の定理の 17 個の順序保存の残りから。`C1Form` はまだ仮定に入っている（`V3ALbBForm.lean` で証明済み）。
- どのファイルも緑で、公理は `propext`・`Classical.choice`・`Quot.sound`: `V3ALbBTerm.lean`・`V3ALbBBase.lean`・`V3ALbBShape.lean`・`V3ALbBMain.lean`・`V3ALbBWire.lean`・`V3ALbBC.lean`・`V3ALbBC1.lean`・`V3ALbBFlow.lean`・`V3ALbBAll.lean`・`V3ALbBForm.lean`・`V3ALbBRuleC.lean`・`V3ALbBFlowA.lean`（`leanman check` で確かめ、ビルドした）。
- このディレクトリの測定: `p1_forms.py`（類、`q` での値）、`p2_chain.py`（`(v, q)` の閉包に沿った上下）、`p3_low.py`（下界の破れる集合と本当の基）、`p4_b1.py`（qn の `r` の枠）、`show.py`（1 つの行列とその展開の値）、`test_tq.py`（qn の項の補題）。ログ: `p3_low_4sets.log`・`p4_b1_4sets.log`・`test_tq_554.log`。
