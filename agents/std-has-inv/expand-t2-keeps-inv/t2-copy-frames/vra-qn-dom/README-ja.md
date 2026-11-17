[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# vra-qn-dom

qn の場合: `r` の段での `s′ = v_N(q)` の成分を、直した `vra` の形で（`T2VRAQNDomN`）

状態: ✅ 証明済み

## 補題

qn の場合（`CL M r = Lc ++ [q]`、`q ≠ r`）。`V = v(r)`、`B = t2B V ρ Lc`、`s′ = qnS M ρ r L q` とする。`M` での `r` の段 `u`（`LevAt M ρ r u`）で `¬ V < u` となるものと、`s′` の段 `u` の成分 `g` について:

`g ≤ Ω_{s′}`、または `g ≤ B`、または（`u ≠ V` かつ `g ≤ B + Ω_{s′}`）、または `V` の段 `u` の成分 `d` で `g ≤ d`。

これは `N = M[n]` の種の枠 `(r, Lc, q)` での、直した `QVRAt` の上界である: 自分の段 `V` では強く、その下では弱い。未証明の補題を使わずに証明されている（2026-11-17、codex。ここで確かめた）: `t2VRAQNDomN_holds`。`V` より下では弱い形 `t2VRAQNDomW_holds`。`V` では `t2VRAQNDom_of_corner` の証明で、角 `B + g′` の場合を `qn_no_corner_V` で除く。使う側はこれを取る（`t2VRASeed_ofV3UN`・`t2VRASeed_ofV3N`・`t2SeedQNDom_ofFN`・`seedVFResV3R7_ofN`）。最上位の定理 `translation_order_res31` と `translation_surj_res41` は、`res30` と `res40` から仮定 `T2VRAQNDom` を除いたもの（`V3TopQNN.lean`）。

前の主張 `T2VRAQNDom`（すべての段で強い上界 `g ≤ Ω_{s′}`、`g ≤ B`、または `V` の成分以下）は、`Lc ≠ []` のとき 26 列の標準形で偽（`Ytosk.AQN.CexV.not_t2VRAQNDom`）。最初のポイントを見よ。`Lc = []` のときは証明されている（`t2VRAQNDom_nil`）。

Lean: `T2VRAQNDomN`, `t2VRAQNDomN_holds`, `t2VRASeed_ofV3UN`, `t2VRASeed_ofV3N`, `t2SeedQNDom_ofFN`, `seedVFResV3R7_ofN` (`V3AQNSeedN.lean`)、`translation_order_res31`, `translation_surj_res41` (`V3TopQNN.lean`)、前の `T2VRAQNDom` (`V3T2VRASeed.lean`)、`T2VRAQNDomW` (`V3AQNWeak.lean`)、`LevAt` (`V3T2VRA.lean`)、`V3AQNTerm.lean`, `V3AQNPath.lean`, `V3AQNCorner.lean`, `V3AQNLow.lean`, `V3AQNUntrig.lean`, `V3AQNCex.lean`, `V3AQNCexFC.lean`, `V3AQNCexQN.lean`（名前空間 `Ytosk.AQN`）

## ツリー

子はない。この補題は葉である。

## ポイント

- **`Lc ≠ []` で偽**（`V3AQNCexQN.lean`、`CexV`）。行列（26 列）:
  `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,1,0)(5,2,1)(6,2,0)(7,3,0)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(5,1,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,0)(11,3,0)(6,2,1)(3,2,1)`。
  標準形で（`CexV.standard`: SRO から展開で着く）、その値は評価の等式を満たし（`CexV.cons`）、配置は qn である（`CexV.config`）: `x` は列 25、`r` は列 4 = `(1,1,0)`、`q` は列 11 = `(2,2,1)`、`Lc = [5]`。`V = 1`、`0` は `r` の道の段（枠 `(0, 4)` が書き換える）、`B = Ω_{ψ_1(Ω_{ω+1})}`、`s′ = ψ_0(B + Ω_ω)`。列 17 = `(5,1,0)` は、`q` の bump 子 12 の下にある `r` の写しで、その最初の数える子（列 18）は列 5 と同じ値を持つ。だから `o(17)` の引数は `B + Ω_ω` で、これは段 `0` での `s′` の成分である。`≤ Ω_{s′}` でも `≤ B` でもなく、`V = 1` は段 `0` で成分 `0` しか持たない（`CexV.not_t2VRAQNDom`）。この行列について、歩の文脈 `StepCtx3` は Lean で証明していない。測った不変条件の欄は、この行列でも、そのすべての接頭辞でも成り立つ（`../../t2-seed-frames/qn-dom-f/cex_check.py`・`cex_inv.py`）。
- **ツリー全体への帰結**（`V3AQNCex.lean`、公理は `propext`・`Classical.choice`・`Quot.sound`）。`Cex.N` は、上の行列の展開 `M[2]` の長さ 33 の接頭辞である。標準形で（`Cex.standard`: SRO から 152 回の展開）、その値は、枠 `(4, 11)` の道の段 `0` で、`Inv3V3` の欄 `VSmallRAll` を破る（`Cex.not_vsmallRAll`）。だから `N` には `Inv3V3` を持つ値の割り当てがなく（`Cex.not_inv3V3`）、**`translation_order_res30` の 17 個の順序の残りは、同時には成り立たない**（`Cex.res30_hyps_false`）: それらがあれば、すべての標準形が `Inv3V3` を持つからである（`inv3V3_res30`）。残りを閉じる前に、`Inv3V3` の欄を変えなければならない。`N` の同じ枠で欄 `FrameClosed` も破れる（`Cex.not_frameClosed`、`V3AQNCexFC.lean`。切り口 `0`、`C = B + 1` で）。
- 目標そのものは、これらの行列で破れない: 接ぎ木の行列 4,793 個とその展開 `M[n]`（`n = 0, …, 3`、19,172 個）のすべてで、`eval(M[n]) < eval(M)` が成り立ち、値はすべて標準形である（`../../t2-seed-frames/qn-dom-f/graft_goal.py`・`graft3_goal.log`）。破れるのは不変条件で、翻訳ではない。
- 見つけ方: `../../t2-seed-frames/qn-dom-f/graft3.py`。悪い根が `r` より上にある `t = 1` の展開は、`r` とその子の、持ち上げた写しを `q` の bump 子の中に置く。そのあと列 `bump(q)` を付ける。26 列の行列は、集合 e3exp の行列 `A = (0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,1,0)(5,2,1)(6,2,0)(7,3,0)(2,2,1)(3,2,1)(4,1,0)`（悪い根は列 0）について、`A[2]` を 25 列で切り、`(3,2,1)` を付けたものである。4 集合の基 124 個から: 標準形 4,793 個、そのうち qn の配置が 3,692 個（すべて `Lc ≠ []`）。主張はそのうち 1,758 個で破れる（`graft3_ext1x_deep2_e3exp_expP_cap200.log`。行列は `graft3_matrices.txt`）。4,793 個の行列そのものは、すべて `VSmallRAll` と `FrameClosed` を満たす。その展開 `M[2]` のうち、1,758 個が `VSmallRAll` を、2,286 個が `FrameClosed` を破る（`graft3_inv_fields.log`）。`T2VRAQNDom`・`T2SeedQNDomF` の破れの数と同じである。2 つの欄を破る標準形で、見つかった最短のものは 30 列（`graft_min_cap200_top120.log`）。集合にはこういう行列がない。そこでは主張の失敗は 0。`qn6.py` で、86 集合のうち 83 個（t2ext・graftA3・graftQ3 以外。`qn6_*.log`）を測り直した: 100 MB 未満の 79 集合で `Lc = []` の枠 236,479 個、`Lc ≠ []` の枠 7,686 個。expPt2 で 391,148 個と 4,068 個。std_b で 65,298 個と 28,098 個。ext2 で 35,841 個と 29 個。ext2n2 で 35,799 個と 29 個。86 集合すべての以前の測定は `tmp/claude/rest86_20261106.log`。
- 証明済みのもの（`V3AQNPath.lean`）と方法。`s′ = V + ω^S` に対して `v_M(q) = V + ω^(S+1)`（`qn_vq_eq`）。`o_M(q) = Ω_{v(q)}`、`o_M(r) = ψ_V(B + Ω_{v(q)})`。最後の列の祖先は、親の最後の数える子で（`cl_last_of_anc`）、書き換える枠は、加数が高い引数をそのまま渡す（`frame_up`）。だから `r` のどの段 `u` も、`o(k) = ψ_u(B + Ω_{v(q)})` となる列 `k` の `v(k)` で（`path_arg`）、`o(k)` の標準形から、段 `u` での `v_M(q)` の成分はすべて `< B + Ω_{v(q)}`（`qn_levels_lt`）。`s′` の成分は `V` か `ω^S` の成分で、`ω^S` の成分は `+1` の違いを除いて `ω^(S+1)` の成分である（`comps_omega_succ`）。`B + Ω_{v(q)}` より小さい `ω^S` の成分は、`≤ B` か、`B = 0` のとき `≤ Ω_{s′}` か、`B ≠ 0`、`g′ ≠ 0` で `B + g′` の形（`qn_cases`）。
- 項の補題（`V3AQNTerm.lean`）: `ω^X = ψ_s(A)`、`ω^(X+1) = ψ_s(A+1)`（`omega_succ_form`）。`[V + ω^X, V + ω^(X+1))` の項はどれも加数 `ω^X` を含む（`size_between_add`）ので、大きさが `ω^X` より小さい項はこの区間にない。よって `ω^X` の成分 `g` について、`g ≤ Ω_{V+ω^(X+1)}` なら `g ≤ Ω_{V+ω^X}`（`le_Om_of_size`）。
- `Lc = []` なら `B = 0` で、残りはない: `t2VRAQNDom_nil`。`Lc ≠ []` なら、ちょうど `B + g′` の形の成分が残る（`t2VRAQNDom_of_corner`・`QNCornerV`）。これが上の破れである。この残りのうち 2 つの部分は起こらないことが証明されている（`V3AQNCorner.lean`）: 段 `V`（`qn_no_corner_V`、`M` の `VSmallF` から）と、`B` の加数が段 `v(q)` にある場合（`qn_corner_levels`）。本当の道の段で、`B` の加数がすべて `v(q)` より上のときには、この成分がある: 残った主張 `QNCornerV2`・`QNNoCorner` は `CexV.M` で破れる（測定、`graft3.py`）。
- 弱い形（`V3AQNWeak.lean`）: 大きさの比較で `B + Ω_{v(q)}` が `B + Ω_{s′}` に下がる（`lt_app_Om_of_size`）ので、`T2VRAQNDomW` はどの `Lc` でも成り立つ（`t2VRAQNDomW_holds`）。これは `T2VRAQNDom` から出る（`t2VRAQNDomW_of`）。評価器と Lean の照合として測った: 接ぎ木の行列 3,692 個で失敗 0。`VSmallRAll` を使う側が、この形の上界（`g ≤ pre + Ω_s`）で足りるかどうかは調べていない。
- 欄の候補（測定済み）: `VW` = `VSmallRAll` の上界 `g ≤ pre` を `g ≤ pre + Ω_s` に替えたもの（高い部分が 0 でない書き換える枠で、親の段 `u ≤ a` について: `g ≤ Ω_s`、または `g ≤ pre + Ω_s`、または `a` の成分以下）。`VSmallRAll` から出る。接ぎ木の行列の展開 `M[2]`・`M[3]` 9,586 個のすべての書き換える枠で、破れ 0。同じところで `VSmallRAll` は 3,516 個の展開で破れる（`../../t2-seed-frames/qn-dom-f/graft_weak.py`・`graft3_weak_forms.log`）。接ぎ木の 2 世代目（基を、接ぎ木の行列の展開から取る。qn の配置の標準形 318 個）でも同じ: `VSmallRAll` は展開 `M[2]` 115 個で破れ、`VW` の破れは 0（`graft5.py`・`graft5_second_generation.log`）。ほかの 67 集合からの接ぎ木（標準形 11,433 個、展開 22,866 個）でも、`VSmallRAll` は 272 個の展開で破れ、`VW` の破れは 0（`graft3b_other_sets_cap60.log`・`graft3b_weak_forms.log`）。Lean では、枠 1 つについての条件が `QVRAtW`（`V3AQNWeak.lean`、`QVRAt.toW`）で、`N` の種の枠 `(r, Lc, q)` ではそれが `T2VRAQNDomW` になり（`qVRAtW_seed_qn`）、証明済みである。この上界を使う側の `relR_frameUL`（`V3ShadowL.lean`）は、仮定 `hVR` として受け取る。その証明が `QVRAtW` で通るかどうかは確かめていない。
- 主張の欄と使う場所。欄は 1 つ。使う場所: `t2VRASeed_of`（`V3T2VRASeed.lean`）が、`N = M[n]` の枠 `(r, Lc, q)` の `VSmallRAll` に使う（`vra_lift` を通して）。`t2SeedQNDom_ofF`（`V3QNDomF.lean`）が、段 `u = V` を `T2SeedQNDom` の第 2 欄に使う。`N` では枠 `(r, Lc, q)` が書き換えるので、主張の全体が使われ、主張の破れは `VSmallRAll N` の破れである。
- ほかの偽の形。
  - 目標から `g ≤ B` を除いた形（`r` の段で、`s′` の成分のうち `V` の成分でないものは `≤ Ω_{s′}`）: 集合の上ですでに偽。100 MB 未満の 79 集合で失敗 6 件（`qn6_small_sets.log`、数え上げ `S1`）。最小の例（20 列）: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(2,1,1)(2,1,1)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(2,1,1)(2,1,1)`、`r` は列 0、`q` は列 12、`V = 0`、`u = 0`、`g = Ω_{Ω_1} + 1`、`s′ = ψ_0(Ω_{Ω_1} + 1)`、`B = Ω_{Ω_{ψ_0(Ω_{Ω_1}+2)}}`。
  - `VSmallRU`（`V3AQNUntrig.lean`）: `VSmallRAll` の上界を、引き金の前提なしに、すべての枠で言ったもの。`T2VRAQNDom` は、項の補題を除けば、`M` の枠 `(r, Lc, q)` でのその場合である（`t2VRAQNDom_of_vqDom`）。集合の上ですでに偽: 上限つきの標本（100 MB 未満の 79 集合のそれぞれ 4,000 個の行列。`qn7.py`・`qn7_small_sets_cap4000.log`）で、書き換えない枠 4,587,046 個のうち失敗 4 件。最小の行列は 42 列で、その枠は型 `t = 2` の歩の枠 `(r, Lc, q)` ではない。`CexV.M` でも偽（`cex_check.py`）。
- `B + g′` の上界を与えない道: 道の書き換える枠での `Inv3V3 M` の欄は、`v(k)` と `k` の前の状態の成分を押さえるもので、引数の成分を押さえない。`M` の枠 `(r, Lc, q)` での `VSmallRAll`・`FrameClosed` は、枠が書き換えないので何も言わない。`M` のどの接頭辞でも、子 `q` の引数は `0` である。これらは証明の隙間ではない。上界そのものが偽である。
- 作業ファイル: `../../t2-seed-frames/qn-dom-f`（測定 `qn1.py` … `qn7.py`、`graft3.py`、`cex_check.py`、`cex_inv.py`、`cex_weak.py`、`gen_cex.py`、`gen_cex2.py` と、それらのログ）。
