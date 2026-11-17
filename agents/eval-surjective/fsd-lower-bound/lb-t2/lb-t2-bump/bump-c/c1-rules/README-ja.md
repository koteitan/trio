[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-rules

場合 C1: すべての `k` についての関係を持つ、流れの 2 つの枠の規則（`C1RuleCA`・`C1RuleBA`）

状態: 🚨 未証明

## 補題

最後の列が `x` である標準形 `M` の `t = 2` の段での、類 bump の場合 C1: `q = P_0(x) ≠ r = P_2(x)`、`q` は `r` の最後の数える子でない、`upg(x − 1) = none`。`ρ` を `M` の値、`τ` を `T = M.take x` の値、`V = v(r)`、`s′ = V + ω^S`（`qnS`。`S` は `1` と、`x` より前の `q` の bump の項の和）、`sh = sh V s′`、`shf = shf V s′` とする。列 `d` と `k` について

- `SVk d`: `fsD(v_M(d), k) < shf^k(v_T(d))`、
- `SAk d`: `d ≠ r` なら `fsD(o_M(d), k) < sh^k(o_T(d))`。`d = r` なら `fsD(X_M, k) < sh^k(X_1)`（`X_M`・`X_1` は `o_M(r)`・`o_T(r)` の引数）。

2 つの規則:

- `C1RuleC`（最後の数える子）: `j < x` が `w < x` の子で、`T` で数える子であり、`w` のそれより後の `x` より前の子は `T` で数える子でなく、`j` は高い列（`HighD M r j`）で、（`v(j)` が変わり、`SVk j`、`CL T j = []`）または（`o(j)` が変わり、`SAk j`）ならば、`SAk w`。
- `C1RuleB`（最後の bump の子）: `w < x` が高い列で、`w ≠ q`、`j ≠ q` が `w` の `x` より前の子のうち最後の bump の子、`k′` が `j` の最後の子、`k′` が高い列で、`k′` で同じ選言が成り立つならば、`SVk w`。

「変わる」は `V3Chg.lean` の集合 `ChgX M x`。`bumpC1Star_of_rules` は、この 2 つの規則と `C1Form`（`X_M ≠ 0`、`X_M` は後続でない）から `BumpC1Star` を証明する。`C1Form` は証明済み（`c1Form_holds`）。

未証明の主張は、すべての `k` についての関係をまとめて持つ 2 つの規則である: `C1RuleCA`・`C1RuleBA` は、`C1RuleC`・`C1RuleB` の `SVk`・`SAk` を `SVall d`（`∀ k, SVk d`）・`SAall d`（`∀ k, SAk d`）に替えたもの。これらは `C1RuleC`・`C1RuleB` から出て（`c1RuleCA_of`・`c1RuleBA_of`）、`BumpC1Star` を与える（`bumpC1Star_of_rulesA`）。

Lean: `ALbB.SVk`, `ALbB.SAk`, `ALbB.C1RuleC`, `ALbB.C1RuleB`, `ALbB.C1Form`, `ALbB.bumpC1Star_of_rules` (`V3ALbBFlow.lean`); `ALbB.c1Form_holds`, `ALbB.hCntRoot2Bump_of_leaves3` (`V3ALbBForm.lean`); `ALbB.FrameC`, `ALbB.sib_before_unchanged`, `ALbB.c1RuleC_frame` (`V3ALbBRuleC.lean`); `ALbB.SVall`, `ALbB.SAall`, `ALbB.C1RuleCA`, `ALbB.C1RuleBA`, `ALbB.c1RuleCA_of`, `ALbB.c1RuleBA_of`, `ALbB.bumpC1Star_of_rulesA`, `ALbB.hCntRoot2Bump_of_leavesA` (`V3ALbBFlowA.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 接いだ族で（2026-11-17、計画のステップ 3。`agents/std-has-inv` の `probe_others_graft.py` と `p8_rules.py`、`surj_graft.log`）: `RuleB` 23,584 件、`RuleC` 47,684 件、失敗 0。
- 狭義の述語での測定（`p8_rules.py`、`k = 0 … 3`、集合 `ChgX` は Lean の定義の閉包として計算）、100 MB より小さい 80 集合の 6,000 個まで（`p8_rules_all_cap6000.log`）: C1 は 4,982 件。`C1RuleC` は `w ≠ r` が 21,004 件、`w = r` が 19,928 件で、例外 0。`C1RuleB` は 19,444 件で、例外 0。源 `SVk q` は 19,928 件中 19,928 件。
- 下の測定は 1 つの `k` についての規則（`C1RuleC`・`C1RuleB`）のもので、そこからすべての `k` についての規則が出る。証明するのはすべての `k` についての規則のほうである: 前提が強い。1 つの `k` での項の形の反例は、`k = 0` での前提を破っている。前提を `k = 0 … 4` で置くと、最後の数える子の規則の項の形は、`cex_term.py` の族（12 件）でも、大きさ 5 までの無作為抽出（13,229 件・12,510 件。`test_allk.py`・`test_allk_5_300000_9.log`）でも反例がない。それより大きい項は試していない。
- 帰着の仕組み: 順序保存の側の流れの帰納法（`V3FlowG2.lean` の `flow_sib2`・`flow_top2`）は、列についての任意の述語 `SV`・`SA` で述べてある。源 `q`（`v` が変わり、`CL T q = []` である列）から `r` まで歩き、`SA r` を返す。`bumpC1Star_of_rules` は `c1_strict_of_rules`（`V3C1Src.lean`）を `SV = SVk`・`SA = SAk` でたどる。
  - 源: `v_M(q) = V + ω^(S+1)`（`AQN.qn_vq_eq`）、`v_T(q) = s′`（`c_vqP_of_un`）、`fsD(V + ω^(S+1), k) < shf^k(s′)`（`fsD_lt_tqN'`、`V3ALbBTerm.lean`）。
  - 上げの規則: `i` が `j` へ上げるなら、`M` でも（`v_upg_eq`）`T` でも（`v_upg_takeG`）`v(i) = v(j)`。よって `SVk j` から `SVk i` が出る。
  - `upg M r` は `r` の高い子ではない: `ruleNR_G`。
- `SAk` が、`r` 以外では `o` の値について、`r` では引数について述べている理由: 高い列 `d` では移しが添字を動かす（`shf^k(v(d)) ≥ v(d)`）ので、`sh^k(o_T(d))` は `o_M(d)` より上になりうるが、そのとき引数については何も出ない。測定（`../p6_cchain.py`、C1 の 1,915 件）: 値の変わる呼び出しの上で、`fsD(old, k) ≤ f^k(new)` は `o` の呼び出し（31,148）、`v` の呼び出し（23,120）、`r` の引数（7,660）のすべてで成り立つ。`f^k(new) ≤ old` は `v` の呼び出しと `r` の引数で成り立ち、`o` の呼び出しの 5,652 件で破れる。`r` と `x` の間の値の変わる列はすべて高い列である（13,567）。
- 2 つの規則の証明に要るものと、あるもの。流れの既存の規則（`V3FlowRulesG.lean` の `ruleC_G`・`ruleB_G`）は `τ` だけについて述べている（`τ` と `sh ∘ τ`）。ここでは 2 つの値が入る。足りないもの: `w` の枠で、鎖の子以外の入力は `M` と `T` で同じ値を持つこと（`ChgX` については `chg_off`: `ChgX` の外で値が等しい、`chg_struct`: 値の変わる `v` は数える子のない topped な列にある）。`T` での `w` の枠は `M` での枠である（`cnt_eqNG`）。
- 未検証、枠の 1 段の案: `a` を鎖の子の古い値、`a* = sh^k(新しい値)` とする。`a ≤ a*` なら枠の単調性を使う（`o` の枠では値 `ψ_v(step v pre ·)` の上で。添字が大きいほうが勝つ）。`a* < a` なら対 `(a, a*)` ははさみうちで、既存の枠の補題 `step_lb`・`omega_lb` が使える。そのあと、ほかの入力についての単調性で、`M` の枠から移した枠へ進む。`step` だけでは添字 `v` について単調でない（`v` が大きくなると引き金が切れることがある）。下の偽の形により、これは `FrameC` だけからは実行できない: 反例では `a < a*` で、枠は子の値について単調でない（古い子では引き金が立ち、新しい子では立たない）。
- `C1Form` は場合 C の全体で証明済み（`c1Form_holds`。`upg(x − 1) = none` を使わない）: `CL M r ≠ []`（`t2_qn_struct`）。`r` のどの子も行 1 が `q` の行 1 以上（`sib_le`。`r` の子で `q` より後のものはない）なので、最後の数える子 `c₀` は `v(c₀) ≠ 0`、`o(c₀) ≠ 1` で、その後の状態は `0` でなく、後続でもない（`step_ne_z`・`step_not_succ`・`step_not_succ_succ`）。
- 規則を項についての主張として見たものは、小さい項でしか成り立たない（`test_rules.py`、大きさ 4 までの標準形の項の無作為抽出。`a = ψ_s(y)` は鎖の子の古い値、`a₂ = ψ_{s₂}(y₂)` は接頭辞での値、`V < s₂`、`a₂ ≤ a`、前提 `fsD(a, k) < sh^k(a₂)`）:
  - TC-o（`V < v`）: `fsD(ψ_v(step(v, pre, a)), k) < sh^k(ψ_v(step(v, pre, a₂)))`。`y` が後続でない 67,781 件で例外 0、その条件なしの 64,705 件でも例外 0。
  - TC-arg（`v = V`）: `fsD(step(V, pre, a), k) < sh^k(step(V, pre, a₂))`。74,450 件と 70,745 件で例外 0。
  - TB（`V ≤ A`）: `fsD(A + ω^(S + ω^(K + a)), k) < shf^k(A + ω^(S + ω^(K + a₂)))`。`y` が後続でなく `a ≠ 1` の 415,242 件で例外 0。その条件を外すと偽（396,600 件中 11,441 件。最小: `V = 0`、`V′ = 2`、`A = Ω_1`、`S = 1`、`K = 0`、`a = ψ_1(1)`、`a₂ = Ω_1`、`k = 0`）。
  - 前提と結論を `≤` にすると、TB は `k = 0` で前提が等号のとき偽（69,828 件中 37 件。`V = 0`、`V′ = ψ_{Ω_{Ω_1}}(0)`、`A = ω`、`S = 1 + 2`、`K = 0`、`a = ψ_1(Ω_1)`、`a₂ = Ω_1`）。`SVk`・`SAk` を狭義にしたのはこのためである。
- `c1RuleC_frame`（証明済み）: `C1RuleC` の行列の部分。規則の前提のもとで、`v_T(w) = v_M(w) = v`、`o_M(w)`・`o_T(w)` の引数は同じ `pre` で `step(v, pre, a)`・`step(v, pre, a₂)`。ここで `a = o_M(j) = ψ_s(y)`、`a₂ = o_T(j) = ψ_{s₂}(y₂)` で、`FrameC` が成り立つ: `V < s₂`、`a₂ ≤ a`、`fsD(a, k) < sh^k(a₂)` と標準形の事実。材料: `sib_before_unchanged`（`j` が `w` の子で `T` で数える子なら、`w` のそれより前の子の下の呼び出しは変わらない: そういう子の下の変化は、その部分木の次の列への上げを通って入る（`ICC`）。その列は `w` の子で、上げの的であり、`T` で topped（`TopC`）なので、`j` ではない。`j` までの距離についての帰納法）。`w` の数える子は `M` と `T` で同じ（`cnt_eqNG`。`q` は `r` でどちらでも数える子でない）。`v(w)` は変わらない（`TopC`）。前の数える子は変わらない（`chg_off`）。`o_T(j) ≤ o_M(j)`（`PO.le`）。`V < v_T(j)`（`high_v`）。
- **偽の形: 最後の数える子の規則を項についての主張として見たもの。** `FrameC` から規則の結論は出ない。標準形の反例（`cex_term.py`・`cex_term.log`。手で作った小さな族の中に 152 個）: `V = 0`、`V′ = 1`、`pre = 0`、`a = ψ_1(Ω_{ω^2})`、`a₂ = Ω_1`、`k = 1`。`fsD(a, 1) < sh(a₂) = Ω_2` だが、古い枠は引き金が立ち、引数は `Ω_{ω^2}` で `fsD(Ω_{ω^2}, 1) = Ω_ω`、一方 `sh(step(0, 0, Ω_1)) = Ω_2 < Ω_ω`。ここで `a` の大きさは 6 で、大きさ 5 までの無作為抽出（次の点）では見つからなかった。側条件「`y = y₂ = 0` または `s₂ = s`」を足しても直らない（反例で成り立っている）。よって `C1RuleC` の証明には、`FrameC` より多くの `a` と `a₂` の関係が要る: 鎖の上では、2 つは値の変わる葉のまわりの同じ文脈である。`C1RuleC` をこれらの項の主張へ帰着した Lean の定理は、取り除いた。
- 未検証、項の主張 TB から `C1RuleB` を証明するのに要るもの: `w` の行 1 の親が変わらないこと（`TopC`: 値の変わる `v` は `P_1` の子を持たない）。`w` のほかの bump の子の子と、`j` の子で `k′` より前のものが変わらないこと（`sib_before_unchanged` はそのままでは使えない: 後ろの子が `T` で数える子であることを要るが、`j` は bump の子である。`j` の前の子は、`k′` が `T` で `j` の数える子なら扱える）。`w` の枠が `M` と `T` で同じこと（`children_take`）。`o_M(k′)` の引数が後続でないこと（選言肢 `SAk k′` の場合。これがないと TB は偽）。`SAk` はそれを運んでいない。
  - 大きさ 5（標本 300,000 個、`test_rules_5_300000_5.log`）: `y` の条件つきの 3 つの狭義の主張は、51,469 件・54,372 件・310,680 件で例外 0。
- 100 MB を超える 6 集合のそれぞれ 100,000 個の標本での測定（`p8_rules_big_cap100000.log`）: C1 は 4,657 件。`C1RuleC` は `w ≠ r` が 23,300 件、`w = r` が 18,628 件。`C1RuleB` は 22,640 件。源は 18,628 件。例外 0。
- 測定: `p8_rules.py`・`test_rules.py`・`cex_term.py`。ログ: `p8_rules_all_cap6000.log`・`test_rules_4_600000_3.log`・`test_rules_5_300000_5.log`・`test_rules_nosucc_4_500000_7.log`（`y` の条件なし）。
