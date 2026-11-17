[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-dom-f

qn の場合: `M[n]` の `q` の種の枠での `FrameDomW` を、`o_N(q)` の形から（`s′` の成分の上界なしで）

状態: ✅ 証明済み

## 補題

qn の場合: `P_0(x) = q ≠ r`、`CL M r = Lc ++ [q]`。`V = v(r)`、`B = t2B V ρ Lc`（`q` の前の状態）、`s′ = qnS M ρ r L q`、`N = M[n]`（`n ≥ 2`）とする。このとき `o_N(q) = ψ_{s′}(B + Ω_{ft})` で、引数の加数はすべて `Ω_{s′+1}` 以上、`ft = s′ + X`。そして `N` の枠 `(r, Lc, q)` で、直した欄 `fc` が成り立つ: `y = B + Ω_{ft}` として `FrameDomW V B s′ (H s′ y)`。

未証明の補題を使わずに証明されている（2026-11-17、codex。ここで確かめた）。形: `seed_last_qnAll`、`seed_last_qnV3All`。接頭辞 `ft = s′ + X` はどの `Lc` でも成り立つ（`T2SeedQNFCAll`、`t2SeedQNFCAll_holds`。`Lc = []` の場合は `t2SeedQNFC_holds` だった）。項の補題: `frameDomW_seed_prefix`（公理は `propext` だけ）: `a ≤ s` かつ `t = s + X` なら `FrameDomW a B s (B + Ω_t)`。`B + Ω_s ≤ C ≤ B + Ω_t` の `C` はどれも `B + γ` の形で、`γ` の先頭の添字は `s` で始まるので、`u ≤ a` での `s` と `B` の成分はすべて `C` の成分になるから。使う側 `seed_frames_qn3W`・`seed_frames_qn3V3W` はこれを取り、自分の段の欄 `T2SeedQNDomV`（証明済み、`t2SeedQNDomV_holds`）だけを読む。種の束 `SeedVFResV3R22` には欄 `qnDomF` がない。最上位の定理は `translation_order_res32`・`translation_surj_res42`（`V3TopQNF.lean`）。

前の主張、`s′` の成分の上界 `T2SeedQNDomF`（すべての切れ目 `u ≤ V` で `g = 0`、`g ≤ B`、`g ≤ Ω_{s′}`、または `B` か `V` の成分以下）は、25 列と 26 列の標準形で偽（`Ytosk.AQN.CexF.not_t2SeedQNDomF`。最初のポイントを見よ）。これは、この枠での強い `FrameDom` のためだけに要っていた。

Lean: `frameDomW_seed_prefix`, `T2SeedQNFCAll`, `G.t2SeedQNFCAll_holds`, `seed_last_qnAll` (`V3QNSeedW.lean`)、`T2SeedQNDomV`, `t2SeedQNDomV_holds`, `seed_frames_qn3W`, `seed_frames_qn3V3W` (`V3QNSeedFramesW.lean`)、`SeedVFResV3R22`, `translation_order_res32`, `translation_surj_res42` (`V3TopQNF.lean`)、前の `T2SeedQNDomF`, `t2SeedQNDom_ofF` (`V3QNDomF.lean`)、`t2SeedQNDomFW_holds` (`V3AQNWeak.lean`)、`V3AQNCexQN.lean`

## ツリー

子はない。この補題は葉である。

## ポイント

- 証明の前に測った（`agents/std-has-inv` の `../../../probe_seed_qn_prefix.py`、`seed_qn_prefix_graft.log`）: 接いだ族の種の枠 66,360 個すべて（`Lc ≠ []` が 21,262 個）で形が成り立つ（`y` の加数はすべて `Ω_{s′+1}` 以上、`y = B + R`、`R` の先頭の添字は `s′` で始まる）。前の上界が破れる `CexV.M` でも成り立つ。
- **偽**（`V3AQNCexQN.lean`、`CexF`）。行列（25 列）:
  `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,1,0)(8,2,1)(5,0,0)(3,2,1)(4,2,1)(5,0,0)(6,1,1)(7,1,1)(8,1,0)(6,1,1)(7,1,1)(4,2,1)`。
  標準形で（`CexF.standard`）、その値は評価の等式を満たし（`CexF.cons`）、配置は qn である（`CexF.config`）: `x` は列 24、`r` は列 8 = `(2,1,0)`、`q` は列 16 = `(3,2,1)`、`Lc = [9]`。`V = ω`、`r` の段は `V` だけで、切り口は `u = 0`。`s′ = ψ_0(Ω_{Ω_{ω²}})` で、切り口 `0` でのその成分 `g = Ω_{Ω_{ω²}}` が 5 つの上界のどれにも入らない（`CexF.not_t2SeedQNDomF`）。この行列について、歩の文脈 `StepCtx3` は Lean で証明していない。測定では、展開 `M[2]` の枠 `(8, 16)` で欄 `FrameClosed`（`tools/fdom_exact.py` の正確な `FrameDom`）が破れ、長さ 33 の標準形の接頭辞ですでに破れる（`cex_inv.py`）。
- **道の段である切り口でも偽**: `../../t2-copy-frames/vra-qn-dom` の 26 列の行列 `CexV.M` で、段 `0` での `s′` の成分 `B + Ω_ω` も 5 つの上界のどれにも入らない（測定、`cex_check.py`）。
- **ツリー全体への帰結**（`V3AQNCex.lean`・`V3AQNCexFC.lean`）: `Inv3V3` の欄 `VSmallRAll` と `FrameClosed` は 33 列の標準形で破れる（`Cex.not_vsmallRAll`・`Cex.not_frameClosed`）。だから `translation_order_res30` の 17 個の順序の残りは、同時には成り立たない（`Cex.res30_hyps_false`）。詳しくは `../../t2-copy-frames/vra-qn-dom`。この補題を真の形で述べるには、先に `Inv3V3` の欄を変えなければならない。
- 目標そのものは破れない: 接ぎ木の行列 4,793 個とその展開 `M[n]`（`n = 0, …, 3`）で、`eval(M[n]) < eval(M)` が成り立ち、値はすべて標準形である（`graft_goal.py`・`graft3_goal.log`）。
- 見つけ方: `graft3.py`（悪い根が `r` より上にある `t = 1` の展開は、`r` とその子の、持ち上げた写しを `q` の bump 子の中に置く。そのあと列 `bump(q)` を付ける）。25 列の行列は、集合 e3exp の行列 `A = (0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,1,0)(8,2,1)(5,0,0)(3,2,1)(4,2,1)(5,1,0)` について、`A[2]` を 24 列で切り、`(4,2,1)` を付けたものである。4 集合の基 124 個から、qn の配置の標準形 3,692 個。主張はそのうち 2,286 個で破れる（`graft3_ext1x_deep2_e3exp_expP_cap200.log`。探索で出た標準形 4,793 個は `graft3_matrices.txt`）。ちょうど 2,286 個の展開 `M[2]` が `FrameClosed` を破り、行列そのものは `FrameClosed` を満たす（`graft_inv.py`・`graft3_inv_fields.log`）。集合にはこういう行列がなく、`qn6.py` で測った 83 集合（86 集合から t2ext・graftA3・graftQ3 を除いたもの）で失敗 0（`qn6_*.log`・`qn4_expPt2.log`）。
- 接ぎ木の行列（`graft3_matrices.txt`、SRO より下の標準形 4,793 個）でのほかの残り。`tmp/claude` と `tools` の既存の測定で測った（`graft_other.py`・`graft_other2.py`、ログは `graft3_other_residuals.log`・`graft3_other_residuals2.log`）: `VDomU`（`../../t2-copy-frames/v-dom` の残り、測定は `measure_vdu.py`）は 59,949 件のうち 177 件で破れ、59 個の行列で起きる。最小の例（29 列）は `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,1,0)(5,2,1)(6,2,1)(7,0,0)(8,1,1)(3,1,0)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(5,1,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,1)(11,0,0)(12,1,1)(7,1,0)(3,2,1)` で、`n = 2`、`i = 5`、`c = 12`、`u = 0`。`T2VRASeedC`（6,636 件）、`T2VRACopyEsc2`（5,340 件）、`T2VRAPre`（81,646 件）、`FDshAt`（7,849 件、うち 2,286 件は前提が偽）、`KAG`（59,949 件）、葉の条件、`T2C2QKids`（16 件）には失敗が数えられなかった。ツリーのそのほかの残りは、これらの行列で測っていない。
- 主張の欄と使う場所。欄は 1 つ（切り口 `u ≤ V` と成分ごとの、5 つの上界）。使う場所は `t2SeedQNDom_ofF`（`V3QNDomF.lean`）だけで、`T2VRAQNDom` と合わせて `T2SeedQNDom` を出す。それを `seed_frames_qn3V3`（`V3SeedVF.lean`）と `seed_frames_qn`（`V3T2SeedFr.lean`）が、`N = M[n]` の種の列 `r`・`q` の枠に使う: 第 1 欄は `frameDom_prefixB`（`FrameDom`。すべての切り口 `u ≤ V` を求める）を通して、第 2 欄は段 `V` で。
- 記法: `S = 1 +`（`q` の `x` より前の子の bump 項）、`s′ = V + ω^S`。切り口は項 `u ≤ V` のこと。`comps u` は、現れる添字との比較を通してだけ `u` による。`r` の段は `V` か道の段（`LevAt`）。
- 証明済みのもの（`../../t2-copy-frames/vra-qn-dom` と共通。方法はそちらに書いた）。`r` の段 `u_0` では、`ω^S` の成分はすべて `< B + Ω_{v(q)}`（`qn_omega_comp_lt`）。切り口 `u ≥ u_0` では `comps u ⊆ comps u_0`。だから `r` の段以上の切り口では `B + g′`（`B ≠ 0`、`g′ ≠ 0`）の形の成分だけが残り（`QNCornerF`）、そのほかの切り口では `≤ Ω_{v(q)}` でない成分だけが残る（`QNLowF`。`r` のどの段でも見えない成分に狭めたものが `QNLowF2`、`qnLowF_of2`）: `t2SeedQNDomF_of_res`・`t2SeedQNDomF_of_res2`・`t2SeedQNDomF_of_res3`。主張が破れるのは、ちょうどこの 2 つの残りである: `QNCornerF2` は `CexV.M` で、`QNLowF2` は `CexF.M` で破れる（測定、`graft3.py`）。
- 2 つの破れ方は別のものである。`r` の段以上の切り口では、成分は `B + g′` で、弱い上界 `g ≤ B + Ω_{s′}` が成り立つ（`t2SeedQNDomFW_holds`）。`r` のどの段より下の切り口（`CexF`）では、成分は `B + Ω_{s′}` 以下でもない。`N = M[2]` の枠では、`o_N(q)` の引数 `y` の成分以下であるが、これは `y` の最後の添字が `s′` で始まるので、自明に成り立つ（`cex_weak.py`）。
- 欄 `FrameClosed` の候補（測定済み）: `FW` = `FrameDom a pre s X` で、`C` の範囲を `pre + Ω_s ≤ C ≤ X` に限ったもの（もとは `pre < C`、`Ω_s < C`、`C ≤ X`）。`tools/lhd_exact.py` の道具で正確に判定した。接ぎ木の行列の展開 `M[2]`・`M[3]` 9,586 個のすべての書き換える枠で、破れ 0。同じところで `FrameClosed` は 4,572 個の展開で破れる（`graft_weak.py`・`graft3_weak_forms.log`）。接ぎ木の 2 世代目（qn の配置の標準形 318 個）では、`FrameClosed` は展開 `M[2]` 134 個で破れ、`FW` の破れは 0（`graft5.py`・`graft5_second_generation.log`）。ほかの 67 集合からの接ぎ木（標準形 11,433 個、うち qn の配置 333 個。主張はそのうち 216 個で破れる。展開 22,866 個）では、`FrameClosed` は 432 個の展開で破れ、`FW` の破れは 0（`graft3b_other_sets_cap60.log`・`graft3b_weak_forms.log`。行列は、ログにある集合名で `CAP=60 OUT=… python3 graft3.py` を流せば作り直せる）。`FrameClosed` を使う側がこれで足りるかどうかは調べていない。86 集合では測っていない（そこでは、`pre = 0` のときの `C = Ω_s` を除いて、`FrameClosed` から出る）。
- 86 集合では、低い切り口に該当があり、すべて満たされている: 100 MB 未満の 79 集合で 63 件（61 件は `g ≤ B`、2 件は `V` の成分）、expPt2 で 33 件（25 件は `g ≤ B`、8 件は `B` の成分）。`B` の成分が要る最小の例（22 列、expPt2）: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(4,0,0)(5,1,1)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(4,0,0)(5,1,0)(3,2,1)`、`r` は列 4、`q` は列 13、`V = 1`、`u = 0`、`g` は `ω^S` の引数で、前の兄弟（列 5）の bump 項の引数で押さえられる。
- `FDomU`（`V3AQNUntrigF.lean`）: 子の前の状態が空でない `M` のすべての枠で、子の添字について、引き金の前提なしに 5 つの上界を言ったもの。この主張は、項の補題を除けば、枠 `(r, Lc, q)` でのその場合である（`t2SeedQNDomF_of_vqDomF`）。集合の上ですでに偽: 上限つきの標本（100 MB 未満の 79 集合のそれぞれ 4,000 個の行列。`qn7.py`・`qn7_small_sets_cap4000.log`）で、書き換えないそういう枠 583,528 個のうち失敗 17 件。最小の行列は 27 列で、その枠は型 `t = 2` の歩の枠 `(r, Lc, q)` ではない。`CexV.M` と `CexF.M` でも偽（`cex_check.py`）。
- 古い `T2SeedQNDom` の第 1 欄は偽で、反例は expPt2（展開した集合の `t = 2` の伸ばし）にだけ現れた。今の形は expPt2 では通り、上の接ぎ木の行列で破れる。新しい形は両方で測ること。
- 1 列落とし（`DropV3`・`VSmallNew`・`q` での `PV2`）は `v_{M.take x}(q) = V + ω^{W_T}` についての主張である。これが `s′` であることは証明されていない。証明されているのは、`Lc = []` の場合の `ω^{W_T} ≤ ω^S`（`qn_take_t1`）。使わなかった。
- 作業ファイル（このディレクトリ）: `qn1.py`（欄ごと）、`qn2.py`（難しい成分）、`qn3.py`（祖先を通る道）、`qn4.py`・`qn5.py`・`qn6.py`（残りを Lean の形で。今のものは `qn6.py`）、`qn7.py`（すべての枠での引き金なしの形）、`graft_corner.py`・`graft2.py`（何も見つからなかった探索）、`graft3.py`（反例を見つけた探索）、`graft_min.py`（最短のもの）、`graft_inv.py`（接ぎ木の行列での 2 つの欄）、`graft_other.py`・`graft_other2.py`（そこでのほかの残り）、`graft_weak.py`（2 つの欄の弱い形の候補）、`graft5.py`（接ぎ木の 2 世代目）、`graft_goal.py`（そこでの目標）、`cex_check.py`・`cex_inv.py`・`cex_weak.py`（反例の確認）、`gen_cex.py`・`gen_cex2.py`（Lean の反例の生成）、`qnshow.py`（1 つの行列の値）、`run_all.sh`・`run_rest.sh`（集合を順に流す）と、それらのログ。
