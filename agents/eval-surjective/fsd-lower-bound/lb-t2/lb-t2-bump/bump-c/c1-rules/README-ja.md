[← Back](../README-ja.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-rules

場合 C1: 最後の bump の子の規則と、最後の数える子の規則のための項についての 2 つの主張（`C1RuleB`・`TermTCo`・`TermTCarg`）

状態: 🚨 未証明

## 補題

最後の列が `x` である標準形 `M` の `t = 2` の段での、類 bump の場合 C1: `q = P_0(x) ≠ r = P_2(x)`、`q` は `r` の最後の数える子でない、`upg(x − 1) = none`。`ρ` を `M` の値、`τ` を `T = M.take x` の値、`V = v(r)`、`s′ = V + ω^S`（`qnS`。`S` は `1` と、`x` より前の `q` の bump の項の和）、`sh = sh V s′`、`shf = shf V s′` とする。列 `d` と `k` について

- `SVk d`: `fsD(v_M(d), k) < shf^k(v_T(d))`、
- `SAk d`: `d ≠ r` なら `fsD(o_M(d), k) < sh^k(o_T(d))`。`d = r` なら `fsD(X_M, k) < sh^k(X_1)`（`X_M`・`X_1` は `o_M(r)`・`o_T(r)` の引数）。

2 つの規則:

- `C1RuleC`（最後の数える子）: `j < x` が `w < x` の子で、`T` で数える子であり、`w` のそれより後の `x` より前の子は `T` で数える子でなく、`j` は高い列（`HighD M r j`）で、（`v(j)` が変わり、`SVk j`、`CL T j = []`）または（`o(j)` が変わり、`SAk j`）ならば、`SAk w`。
- `C1RuleB`（最後の bump の子）: `w < x` が高い列で、`w ≠ q`、`j ≠ q` が `w` の `x` より前の子のうち最後の bump の子、`k′` が `j` の最後の子、`k′` が高い列で、`k′` で同じ選言が成り立つならば、`SVk w`。

「変わる」は `V3Chg.lean` の集合 `ChgX M x`。`bumpC1Star_of_rules` は、この 2 つの規則と `C1Form`（`X_M ≠ 0`、`X_M` は後続でない）から `BumpC1Star` を証明する。`C1Form` は証明済み（`c1Form_holds`）。

`C1RuleC` は、標準形の項についての 2 つの主張から証明される（`c1RuleC_of_terms`）。`V < V′`、`sh = sh V V′`、`a = ψ_s(y)`、`a₂ = ψ_{s₂}(y₂)`、`V < s₂`、`a₂ ≤ a`、`fsD(a, k) < sh^k(a₂)` のとき

- `TermTCo`: `V < v` なら `fsD(ψ_v(step(v, pre, a)), k) < sh^k(ψ_v(step(v, pre, a₂)))`、
- `TermTCarg`: `fsD(step(V, pre, a), k) < sh^k(step(V, pre, a₂))`。

未証明: `C1RuleB`・`TermTCo`・`TermTCarg`。

Lean: `ALbB.SVk`, `ALbB.SAk`, `ALbB.C1RuleC`, `ALbB.C1RuleB`, `ALbB.C1Form`, `ALbB.bumpC1Star_of_rules` (`V3ALbBFlow.lean`); `ALbB.c1Form_holds`, `ALbB.hCntRoot2Bump_of_leaves3` (`V3ALbBForm.lean`); `ALbB.TermTCo`, `ALbB.TermTCarg`, `ALbB.sib_before_unchanged`, `ALbB.c1RuleC_of_terms` (`V3ALbBRuleC.lean`); `ALbB.hCntRoot2Bump_fin` (`V3ALbBFin.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 狭義の述語での測定（`p8_rules.py`、`k = 0 … 3`、集合 `ChgX` は Lean の定義の閉包として計算）、100 MB より小さい 80 集合の 6,000 個まで（`p8_rules_all_cap6000.log`）: C1 は 4,982 件。`C1RuleC` は `w ≠ r` が 21,004 件、`w = r` が 19,928 件で、例外 0。`C1RuleB` は 19,444 件で、例外 0。源 `SVk q` は 19,928 件中 19,928 件。
- 帰着の仕組み: 順序保存の側の流れの帰納法（`V3FlowG2.lean` の `flow_sib2`・`flow_top2`）は、列についての任意の述語 `SV`・`SA` で述べてある。源 `q`（`v` が変わり、`CL T q = []` である列）から `r` まで歩き、`SA r` を返す。`bumpC1Star_of_rules` は `c1_strict_of_rules`（`V3C1Src.lean`）を `SV = SVk`・`SA = SAk` でたどる。
  - 源: `v_M(q) = V + ω^(S+1)`（`AQN.qn_vq_eq`）、`v_T(q) = s′`（`c_vqP_of_un`）、`fsD(V + ω^(S+1), k) < shf^k(s′)`（`fsD_lt_tqN'`、`V3ALbBTerm.lean`）。
  - 上げの規則: `i` が `j` へ上げるなら、`M` でも（`v_upg_eq`）`T` でも（`v_upg_takeG`）`v(i) = v(j)`。よって `SVk j` から `SVk i` が出る。
  - `upg M r` は `r` の高い子ではない: `ruleNR_G`。
- `SAk` が、`r` 以外では `o` の値について、`r` では引数について述べている理由: 高い列 `d` では移しが添字を動かす（`shf^k(v(d)) ≥ v(d)`）ので、`sh^k(o_T(d))` は `o_M(d)` より上になりうるが、そのとき引数については何も出ない。測定（`../p6_cchain.py`、C1 の 1,915 件）: 値の変わる呼び出しの上で、`fsD(old, k) ≤ f^k(new)` は `o` の呼び出し（31,148）、`v` の呼び出し（23,120）、`r` の引数（7,660）のすべてで成り立つ。`f^k(new) ≤ old` は `v` の呼び出しと `r` の引数で成り立ち、`o` の呼び出しの 5,652 件で破れる。`r` と `x` の間の値の変わる列はすべて高い列である（13,567）。
- 2 つの規則の証明に要るものと、あるもの。流れの既存の規則（`V3FlowRulesG.lean` の `ruleC_G`・`ruleB_G`）は `τ` だけについて述べている（`τ` と `sh ∘ τ`）。ここでは 2 つの値が入る。足りないもの: `w` の枠で、鎖の子以外の入力は `M` と `T` で同じ値を持つこと（`ChgX` については `chg_off`: `ChgX` の外で値が等しい、`chg_struct`: 値の変わる `v` は数える子のない topped な列にある）。`T` での `w` の枠は `M` での枠である（`cnt_eqNG`）。
- 未検証、枠の 1 段の案: `a` を鎖の子の古い値、`a* = sh^k(新しい値)` とする。`a ≤ a*` なら枠の単調性を使う（`o` の枠では値 `ψ_v(step v pre ·)` の上で。添字が大きいほうが勝つ）。`a* < a` なら対 `(a, a*)` ははさみうちで、既存の枠の補題 `step_lb`・`omega_lb` が使える。そのあと、ほかの入力についての単調性で、`M` の枠から移した枠へ進む。`step` だけでは添字 `v` について単調でない（`v` が大きくなると引き金が切れることがある）。
- `C1Form` は場合 C の全体で証明済み（`c1Form_holds`。`upg(x − 1) = none` を使わない）: `CL M r ≠ []`（`t2_qn_struct`）。`r` のどの子も行 1 が `q` の行 1 以上（`sib_le`。`r` の子で `q` より後のものはない）なので、最後の数える子 `c₀` は `v(c₀) ≠ 0`、`o(c₀) ≠ 1` で、その後の状態は `0` でなく、後続でもない（`step_ne_z`・`step_not_succ`・`step_not_succ_succ`）。
- 規則を項についての主張として見たもの（`test_rules.py`、大きさ 4 までの標準形の項の無作為抽出。`a = ψ_s(y)` は鎖の子の古い値、`a₂ = ψ_{s₂}(y₂)` は接頭辞での値、`V < s₂`、`a₂ ≤ a`、前提 `fsD(a, k) < sh^k(a₂)`）:
  - TC-o（`V < v`）: `fsD(ψ_v(step(v, pre, a)), k) < sh^k(ψ_v(step(v, pre, a₂)))`。`y` が後続でない 67,781 件で例外 0、その条件なしの 64,705 件でも例外 0。
  - TC-arg（`v = V`）: `fsD(step(V, pre, a), k) < sh^k(step(V, pre, a₂))`。74,450 件と 70,745 件で例外 0。
  - TB（`V ≤ A`）: `fsD(A + ω^(S + ω^(K + a)), k) < shf^k(A + ω^(S + ω^(K + a₂)))`。`y` が後続でなく `a ≠ 1` の 415,242 件で例外 0。その条件を外すと偽（396,600 件中 11,441 件。最小: `V = 0`、`V′ = 2`、`A = Ω_1`、`S = 1`、`K = 0`、`a = ψ_1(1)`、`a₂ = Ω_1`、`k = 0`）。
  - 前提と結論を `≤` にすると、TB は `k = 0` で前提が等号のとき偽（69,828 件中 37 件。`V = 0`、`V′ = ψ_{Ω_{Ω_1}}(0)`、`A = ω`、`S = 1 + 2`、`K = 0`、`a = ψ_1(Ω_1)`、`a₂ = Ω_1`）。`SVk`・`SAk` を狭義にしたのはこのためである。
- `c1RuleC_of_terms`（証明済み）: `C1RuleC` の行列の部分。`sib_before_unchanged`: `j` が `w` の子で `T` で数える子なら、`w` のそれより前の子の下の呼び出しは変わらない（そういう子の下の変化は、その部分木の次の列への上げを通って入る（`ICC`）。その列は `w` の子で、上げの的であり、`T` で topped（`TopC`）なので、`j` ではない。`j` までの距離についての帰納法）。`w` の数える子は `M` と `T` で同じ（`cnt_eqNG`。`q` は `r` でどちらでも数える子でない）、`v(w)` は変わらない（`TopC`）、前の数える子は変わらない（`chg_off`）、`o_T(j) ≤ o_M(j)`（`PO.le`）、`V < v_T(j)`（`high_v`）。
- 未検証、項の主張 TB から `C1RuleB` を証明するのに要るもの: `w` の行 1 の親が変わらないこと（`TopC`: 値の変わる `v` は `P_1` の子を持たない）。`w` のほかの bump の子の子と、`j` の子で `k′` より前のものが変わらないこと（`sib_before_unchanged` はそのままでは使えない: 後ろの子が `T` で数える子であることを要るが、`j` は bump の子である。`j` の前の子は、`k′` が `T` で `j` の数える子なら扱える）。`w` の枠が `M` と `T` で同じこと（`children_take`）。`o_M(k′)` の引数が後続でないこと（選言肢 `SAk k′` の場合。これがないと TB は偽）。`SAk` はそれを運んでいない。
  - 大きさ 5（標本 300,000 個、`test_rules_5_300000_5.log`）: `y` の条件つきの 3 つの狭義の主張は、51,469 件・54,372 件・310,680 件で例外 0。
- 測定: `p8_rules.py`・`test_rules.py`。ログ: `p8_rules_all_cap6000.log`・`test_rules_4_600000_3.log`・`test_rules_5_300000_5.log`・`test_rules_nosucc_4_500000_7.log`（`y` の条件なし）。
