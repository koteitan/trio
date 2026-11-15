[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-root-frames

C2 の場合: すべての `M[n]` で `r` の枠が種の性質を満たす（`SeedFr QPF`・`SeedFr QVF`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

C2 の場合: `P_0(x) = q ≠ r`、`q` は `r` の最後の数える子でない、`upg M (x − 1) = some k`。`n ≥ 2` と、`Good3` を満たす `M[n]` の付値 `σ` について、`M[n]` での種の列 `r` の各枠は、`QPF`（`PH3cG`・`FC3` のための種の性質）と `QVF`（`VSmallF`・`FrameClosed` のための種の性質）を満たす。

`hC2r_QPF_of_below_cutB` と `hC2r_QVF_of_below_cutB` は、2 つの欄 `C2r` を、`T2BelowAtV3U2`（`../../t2-below`）、兄弟の仮定 `HSibColV3`（`../../sibling-v-le`）、残り 1 つ `C2QCutB`（下の子）から証明する。`hVF21_of_below_cutB` は、これらとほかの 2 つの欄から `translation_order_res30` の仮定 `hVF21` を組み立てる。ほかの入力はもう仮定ではない: `C2Kids6` は `T2BelowAtV3U2` から出る（`hK6_of_below`。`../../c2-kids` では未証明の補題なしでも証明されている）。根の関係 `hC2R4`（`../../c2-root-rel`）は `C2QCutB` から出る（`hC2R4_of_cutB`）。

Lean: `SeedFr` (`V3PSeedAllG.lean`), `QPF` (`V3SeedPFAll.lean`), `QVF` (`V3SeedVFAll.lean`); fields `SeedPFResV3R19.C2r`, `SeedVFResV3R21.C2r`; `C2QFrame`, `snoc_split`, `m_frames`, `seedFr_QPF_C2`, `seedFr_QVF_C2`, `hC2r_QPF_of`, `hC2r_QVF_of`, `hVF21_of`, `hSh_holds`, `C2QFrameW`, `c2QFrame_of_W`, `hQf_of_W`, `hC2r_QPF_of_q`, `hC2r_QVF_of_q`, `hVF21_of_q`, `hC2r_QPF_of_qW`, `hC2r_QVF_of_qW`, `hVF21_of_qW`, `C2QFrameD`, `c2QFrame_of_D`, `hQf_of_D`, `hC2r_QPF_of_qD`, `hC2r_QVF_of_qD`, `hVF21_of_qD`, `C2QFrameM`, `c2QFrameD_of_M`, `hQf_of_M`, `hC2r_QPF_of_qM`, `hC2r_QVF_of_qM`, `hVF21_of_qM` (`V3AC2Root.lean`, 名前空間 `Ytosk.AC2`); `C2QFrameX`, `c2QFrame_of_X`, `hQf_of_X`, `hC2r_QPF_of_qX`, `hC2r_QVF_of_qX`, `hVF21_of_qX`, `hC2r_QPF_of_below_X`, `hC2r_QVF_of_below_X`, `hVF21_of_below_X` (`V3AC2QX.lean`); `C2QCut`, `c2QFrameX_of_cut`, `hQX_of_cut`, `hC2r_QPF_of_qCut`, `hC2r_QVF_of_qCut`, `hVF21_of_qCut`, `hC2r_QPF_of_below_cut`, `hC2r_QVF_of_below_cut`, `hVF21_of_below_cut` (`V3AC2QCut.lean`); `C2QCutL`, `c2QCut_of_cutL`, `hQCut_of_cutL`, `hC2R4_of_cutL`, `hC2r_QPF_of_below_cutL`, `hC2r_QVF_of_below_cutL`, `hVF21_of_below_cutL` (`V3AC2QCutL.lean`); `C2QCutA`, `qnS_lhdE`, `c2QCutL_of_A`, `hL_of_A`, `hC2R4_of_cutA`, `hC2r_QPF_of_below_cutA`, `hC2r_QVF_of_below_cutA`, `hVF21_of_below_cutA` (`V3AC2QCutA.lean`); `C2QCutB`, `c2_lo_zero`, `c2QCutA_of_B`, `hA_of_B`, `hC2R4_of_cutB`, `hC2r_QPF_of_below_cutB`, `hC2r_QVF_of_below_cutB`, `hVF21_of_below_cutB` (`V3AC2QCutB.lean`); `C2SeedFact`, `c2SeedFact_holds`, `c2QFrame_of_X_seed`, `hSF_holds`, `hQf_min`, `hC2r_QPF_min`, `hC2r_QVF_min`, `hVF21_min` (`V3AC2Min.lean`); `hC2r_QPF_of_below`, `hC2r_QVF_of_below`, `hVF21_of_below`, `hC2r_QPF_of_below_W`, `hC2r_QVF_of_below_W`, `hVF21_of_below_W`, `hC2r_QPF_of_below_D`, `hC2r_QVF_of_below_D`, `hVF21_of_below_D`, `hVF21_of_below_M` (`V3AC2Kids.lean`)

## ツリー

- 🚨 [c2-q-frame](c2-q-frame/README-ja.md) — C2 の場合: `M[n]` での `q` の前の状態は、`M` での `r` の状態の部分項 1 つを置き換えたものである（`C2QCutB`）

依存（子ではない）: [t2-below](../../t2-below/README-ja.md), [sibling-v-le](../../sibling-v-le/README-ja.md)

## ポイント

- 枠。`CL N r = CL M r ++ [q]`、`v_N(r) = v_M(r)`（`T2C2Kids`）、`CL M r = Lc0 ++ [c0]` で `CL M r ≠ []`（`t2_qn_struct`）。だから `N` での `r` の枠は 3 種類: `c0` より前（子が `Lc0` の中）、`c0` の枠、`q` の枠。
- 欄と、それを使う場所。`QPF = QPHs ∧ QF3s` は `seed_frames_PFV3`（`V3SeedPFAll.lean`）が `M[n]` の `PH3cG`・`FC3` のために読む（入力 `hSF`・`hSP`）。`QVF = QVSF ∧ QFCo` は `seed_frames_VFV3`（`V3SeedVFAll.lean`）が `M[n]` の `VSmallF`・`FrameClosed` のために読む（入力 `hN`）。`QPHs`・`QF3s`・`QFC` は枠が書き換えるとき（状態 `< y` かつ `Ω_V < ψ_s(y)`）だけ何かを求める。`QVSF` はすべての枠で求める。
- 証明済み（`seedFr_QPF_C2`・`seedFr_QVF_C2`、緑、公理は `propext`・`Classical.choice`・`Quot.sound`）:
  - `c0` より前の枠: 値は `M` のものと同じ（`T2C2Kids`）なので、性質は `M` の不変条件（`ph`・`fc3`・`vs`・`fc`・`fo`）そのもの。
  - `c0` の枠: 前の状態は `M` のもので、子は `◁` で下がるか変わらない（`C2LastShape`。`c2LastShape_holds` で `T2BelowAtV3U2` から証明済み。`../../c2-root-rel` を参照）。`QPHs`・`QF3s`・`QFCo` は `qT2P_low`・`qT2F_low`・`qFCo_low` で下がった子へ移る。`QVSF` は、`c0` の添字が変わるとき（そのとき `c0` は引数なし）`vs_changed_bound` で出る。
  - `q` の枠: `QF3s` は空虚（状態のリストが空でない）。子が標準形であることは `Good3` から。`QPHs`・`QVSF`・`QFC` が主張 `C2QFrame` である。これは、2 つの状態 `X'`（`N` での `q` の前）と `X_M`（`M` での `r`）についての 1 つの主張から出る: `X'` は `X_M` の、段 `v_N(q)` での G3 の切り口である（`C2QCut`）。根の関係 `T2C2RootRel4` と `T2BelowAtV3U2` の種の事実を合わせて使う（`c2QFrameX_of_cut`・`c2QFrame_of_X`。詳しくは `c2-q-frame`）。残りに `q` の値は現れない。置き換えられる添字が `v_N(q)` に対して `◁` の上にあるという条件をつけると（`C2QCutL`）、切り口は根の関係も与える（`lhd_of_cutLN`）。置き換えられる添字は `v_M(q)` で、`v_N(q)` は `v_M(q)` と等しいか `◁`（`qnS_lhdE`、証明済み）。`q` の枠には、`X_M` の `Ω_{v_N(q)+1}` での低い部分が 0 であることも要る。これは `HSibColV3` から出る（`c2_lo_zero`: `c0` と `q` は同じ列の兄弟なので `v_N(q) < v_M(q) ≤ v_M(c0)`）。だから残りは `C2QCutB`（添字 `v_M(q)` での切り口）だけである。
- 以前の残り `C2QFrameM`・`C2QFrameD` は偽である: その支配の欄が、接ぎ木で作った C2 の行列で破れる（最小は 34 列。`c2-q-frame`）。名前に `M`・`D` のつく入口の定理は Lean のファイルに残してあるが、仮定が偽である。
- 欄ごと・枠ごとの測定（`probe_c2r.py`、ログ `probe_c2r_86sets.log`。86 集合の C2 の行列 2,462 個、`n = 2, 3, 4`、7,386 組）で失敗 0:
  - `c0` より前: 6 枠（`Lc0 ≠ []` の行列は 2 個だけ）。
  - `c0`: `QVSF` 7,386 件。枠が書き換えるのは 516 組（`QFC` 516 件）。`QPHs` と `QF3s` は該当なし（枠が書き換えるとき、前の状態は 0 で高い部分も 0）。
  - `q`: 7,386 組すべてで枠が書き換え、状態は 0 でない。`QPHs`・`QFC`・`QVSF` がそれぞれ 7,386 件。
- 生成した C2 の行列での測定（`../../c2-root-rel/probe_c2res.py`、ログ `../../c2-root-rel/probe_c2res_gen.log`・`probe_c2res_gen_s13.log`）: `C2LastShape` と `C2QFrame` の 3 欄は、さらに 3,001 個の行列（`n = 2, 3`、6,002 組）と、第 3 世代の 1,441 個（2,882 組）で失敗 0。
- 接ぎ木で作った C2 の行列（`../../c2-root-rel/graft_c2.py`。9,471 + 4,885 個、`n = 2, 3`、28,712 組。第 2 世代の 6,528 個、13,056 組は `probe_c2res.py` だけ。ログ `probe_c2res_graft_g2.log`）での測定で失敗 0: 枠ごとの測定は `probe_c2r.py`（ログ `probe_c2r_graft_a.log`・`probe_c2r_graft_b.log`）、`C2LastShape`・`C2QFrame` の各欄・`T2C2RootRel4` は `../../c2-root-rel/probe_c2res.py`（ログはそこの `probe_c2res_graft_a.log`・`probe_c2res_graft_b.log`）。だから 2 つの目標は、qn の場合が破れる接ぎ木の行列（`../qn-dom-f`）でも成り立つ。
- 未証明の補題 `T2BelowAtV3U2` から使うのは 2 つの帰結だけである: `C2LastShape`（`c0` の枠に使う）と、種の事実 `C2SeedFact`（`o_N(r) ◁ o_M(r)`。`q` の枠に使う）。`hC2r_QPF_min`・`hC2r_QVF_min`・`hVF21_min`（`V3AC2Min.lean`、緑）は、`T2BelowAtV3U2` の代わりにこの 2 つの主張を、`HSibColV3`・`C2QCutB` と一緒に受け取る。`C2Kids6` は `hK6_holds` から取る。`T2BelowAtV3U2` が言い直されても、C2 の欄に要るのはこの 2 つの帰結だけである。
- 入口の定理は最上位の定理に合う: `draft_plug_check.lean`（このディレクトリの下書き。ライブラリの root ではない。`leanman check` は exit 0）が、`translation_order_res30` を `hVF21 := hVF21_of_below_cutB hBXU2 hSib3 hCb hqr hqn`、`hK6 := Ytosk.AQS.hK6_holds`、`hC2R4 := hC2R4_of_cutB hCb` で適用する。だから最上位の定理の仮定の一覧で、`hK6`・`hC2R4`・`hVF21` の 2 つの欄 `C2r` は、1 つの主張 `C2QCutB` に置き換えられる。
- ここの証明が使う、未証明の補題 `T2BelowAtV3U2` の 2 つの事実を直接測定した（`probe_seedfact.py`、ログ `probe_seedfact.log`。C2 の行列 26,911 個。接ぎ木の 2 世代を含む。`n = 2, 3`、53,822 組）。失敗 0: 種の事実 `o_N(r) ◁ o_M(r)`（`◁` は厳密な判定）と `C2LastShape`。展開の接頭辞の中から見つけた C2 の行列の 652 組でも同じ（`probe_seedfact_prefix.log`）。
- 関連: `../../c2-root-rel` は `c0` のあとの状態に同じ `C2LastShape` を使う。
