[← Back](../README-ja.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-rules

場合 C1: `o_A(r)` の引数は後続でない、および流れの 2 つの枠の規則（`C1Form`・`C1RuleC`・`C1RuleB`）

状態: 🚨 未証明

## 補題

最後の列が `x` である標準形 `M` の `t = 2` の段での、類 bump の場合 C1: `q = P_0(x) ≠ r = P_2(x)`、`q` は `r` の最後の数える子でない、`upg(x − 1) = none`。`ρ` を `M` の値、`τ` を `T = M.take x` の値、`V = v(r)`、`s′ = V + ω^S`（`qnS`。`S` は `1` と、`x` より前の `q` の bump の項の和）、`sh = sh V s′`、`shf = shf V s′` とする。列 `d` と `k` について

- `SVk d`: `fsD(v_M(d), k) ≤ shf^k(v_T(d))`、
- `SAk d`: `d ≠ r` なら `fsD(o_M(d), k) ≤ sh^k(o_T(d))`。`d = r` なら `fsD(X_M, k) ≤ sh^k(X_1)`（`X_M`・`X_1` は `o_M(r)`・`o_T(r)` の引数）。

3 つの主張:

- `C1Form`: `X_M ≠ 0`、かつ `X_M` は後続でない。
- `C1RuleC`（最後の数える子）: `j < x` が `w < x` の子で、`T` で数える子であり、`w` のそれより後の `x` より前の子は `T` で数える子でなく、`j` は高い列（`HighD M r j`）で、（`v(j)` が変わり、`SVk j`、`CL T j = []`）または（`o(j)` が変わり、`SAk j`）ならば、`SAk w`。
- `C1RuleB`（最後の bump の子）: `w < x` が高い列で、`w ≠ q`、`j ≠ q` が `w` の `x` より前の子のうち最後の bump の子、`k′` が `j` の最後の子、`k′` が高い列で、`k′` で同じ選言が成り立つならば、`SVk w`。

「変わる」は `V3Chg.lean` の集合 `ChgX M x`。`bumpC1Star_of_rules` は、この 3 つの主張から `BumpC1Star` を証明する。

Lean: `ALbB.SVk`, `ALbB.SAk`, `ALbB.C1Form`, `ALbB.C1RuleC`, `ALbB.C1RuleB`, `ALbB.bumpC1Star_of_rules` (`V3ALbBFlow.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 測定（`p8_rules.py`、`k = 0 … 3`、集合 `ChgX` は Lean の定義の閉包として計算）、100 MB より小さい 80 集合の 6,000 個まで（`p8_rules_all_cap6000.log`）: C1 は 4,982 件。`C1Form` は 4,982 件中 4,982 件。`C1RuleC` は `w ≠ r` が 21,004 件、`w = r` が 19,928 件で、例外 0。`C1RuleB` は 19,444 件で、例外 0。源 `SVk q` は 19,928 件中 19,928 件。
- 帰着の仕組み: 順序保存の側の流れの帰納法（`V3FlowG2.lean` の `flow_sib2`・`flow_top2`）は、列についての任意の述語 `SV`・`SA` で述べてある。源 `q`（`v` が変わり、`CL T q = []` である列）から `r` まで歩き、`SA r` を返す。`bumpC1Star_of_rules` は `c1_strict_of_rules`（`V3C1Src.lean`）を `SV = SVk`・`SA = SAk` でたどる。
  - 源: `v_M(q) = V + ω^(S+1)`（`AQN.qn_vq_eq`）、`v_T(q) = s′`（`c_vqP_of_un`）、`fsD(V + ω^(S+1), k) < shf^k(s′)`（`fsD_lt_tqN'`、`V3ALbBTerm.lean`）。
  - 上げの規則: `i` が `j` へ上げるなら、`M` でも（`v_upg_eq`）`T` でも（`v_upg_takeG`）`v(i) = v(j)`。よって `SVk j` から `SVk i` が出る。
  - `upg M r` は `r` の高い子ではない: `ruleNR_G`。
- `SAk` が、`r` 以外では `o` の値について、`r` では引数について述べている理由: 高い列 `d` では移しが添字を動かす（`shf^k(v(d)) ≥ v(d)`）ので、`sh^k(o_T(d))` は `o_M(d)` より上になりうるが、そのとき引数については何も出ない。測定（`../p6_cchain.py`、C1 の 1,915 件）: 値の変わる呼び出しの上で、`fsD(old, k) ≤ f^k(new)` は `o` の呼び出し（31,148）、`v` の呼び出し（23,120）、`r` の引数（7,660）のすべてで成り立つ。`f^k(new) ≤ old` は `v` の呼び出しと `r` の引数で成り立ち、`o` の呼び出しの 5,652 件で破れる。`r` と `x` の間の値の変わる列はすべて高い列である（13,567）。
- 2 つの規則の証明に要るものと、あるもの。流れの既存の規則（`V3FlowRulesG.lean` の `ruleC_G`・`ruleB_G`）は `τ` だけについて述べている（`τ` と `sh ∘ τ`）。ここでは 2 つの値が入る。足りないもの: `w` の枠で、鎖の子以外の入力は `M` と `T` で同じ値を持つこと（`ChgX` については `chg_off`: `ChgX` の外で値が等しい、`chg_struct`: 値の変わる `v` は数える子のない topped な列にある）。`T` での `w` の枠は `M` での枠である（`cnt_eqNG`）。
- 未検証、枠の 1 段の案: `a` を鎖の子の古い値、`a* = sh^k(新しい値)` とする。`a ≤ a*` なら枠の単調性を使う（`o` の枠では値 `ψ_v(step v pre ·)` の上で。添字が大きいほうが勝つ）。`a* < a` なら対 `(a, a*)` ははさみうちで、既存の枠の補題 `step_lb`・`omega_lb` が使える。そのあと、ほかの入力についての単調性で、`M` の枠から移した枠へ進む。`step` だけでは添字 `v` について単調でない（`v` が大きくなると引き金が切れることがある）。
- `C1Form`: `X_M ≠ 0` は `CL M r ≠ []`（`t2_qn_struct`）から出る。「後続でない」には、`r` の最後の数える子の値が `1` でないことが要る。試していない。
- 測定: `p8_rules.py`。ログ: `p8_rules_all_cap1000.log`・`p8_rules_all_cap6000.log`。
