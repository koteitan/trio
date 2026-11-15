[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-rules

case C1: the rule of the last bump child, and two statements about terms for the rule of the last counted child (`C1RuleB`, `TermTCo`, `TermTCarg`)

Status: 🚨 open

## Lemma

Case C1 of class bump at a `t = 2` step of a standard `M` with last column `x`: `q = P_0(x) ≠ r = P_2(x)`, `q` is not the last counted child of `r`, `upg(x − 1) = none`. Let `ρ` be the valuation of `M`, `τ` the valuation of `T = M.take x`, `V = v(r)`, `s′ = V + ω^S` (`qnS`; `S` is `1` plus the bump terms of `q` before `x`), `sh = sh V s′`, `shf = shf V s′`. For a column `d` and `k`:

- `SVk d`: `fsD(v_M(d), k) < shf^k(v_T(d))`,
- `SAk d`: `fsD(o_M(d), k) < sh^k(o_T(d))` for `d ≠ r`; for `d = r`: `fsD(X_M, k) < sh^k(X_1)`, with `X_M`, `X_1` the arguments of `o_M(r)`, `o_T(r)`.

Two rules:

- `C1RuleC` (the last counted child): if `j < x` is a child of `w < x`, counted in `T`, no later child `< x` of `w` is counted in `T`, `j` is high (`HighD M r j`), and (`v(j)` changes, `SVk j`, `CL T j = []`) or (`o(j)` changes, `SAk j`), then `SAk w`.
- `C1RuleB` (the last bump child): if `w < x` is high, `w ≠ q`, `j ≠ q` is the last bump child of `w` among its children `< x`, `k′` is the last child of `j`, `k′` is high, and the same alternative holds at `k′`, then `SVk w`.

"Changes" is the set `ChgX M x` of `V3Chg.lean`. `bumpC1Star_of_rules` proves `BumpC1Star` from the two rules and `C1Form` (`X_M ≠ 0`, `X_M` not a successor), which is proved (`c1Form_holds`).

`C1RuleC` is proved from two statements about standard terms (`c1RuleC_of_terms`). With `V < V′`, `sh = sh V V′`, `a = ψ_s(y)`, `a₂ = ψ_{s₂}(y₂)`, `V < s₂`, `a₂ ≤ a` and `fsD(a, k) < sh^k(a₂)`:

- `TermTCo`: for `V < v`, `fsD(ψ_v(step(v, pre, a)), k) < sh^k(ψ_v(step(v, pre, a₂)))`,
- `TermTCarg`: `fsD(step(V, pre, a), k) < sh^k(step(V, pre, a₂))`.

Open: `C1RuleB`, `TermTCo`, `TermTCarg`.

Lean: `ALbB.SVk`, `ALbB.SAk`, `ALbB.C1RuleC`, `ALbB.C1RuleB`, `ALbB.C1Form`, `ALbB.bumpC1Star_of_rules` (`V3ALbBFlow.lean`); `ALbB.c1Form_holds`, `ALbB.hCntRoot2Bump_of_leaves3` (`V3ALbBForm.lean`); `ALbB.TermTCo`, `ALbB.TermTCarg`, `ALbB.sib_before_unchanged`, `ALbB.c1RuleC_of_terms` (`V3ALbBRuleC.lean`); `ALbB.hCntRoot2Bump_fin` (`V3ALbBFin.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Measured with the strict predicates (`p8_rules.py`, `k = 0 … 3`, the set `ChgX` computed as the closure of its Lean definition), the 80 sets below 100 MB capped at 6,000 each (`p8_rules_all_cap6000.log`): 4,982 instances of C1; `C1RuleC` 21,004 instances with `w ≠ r` and 19,928 with `w = r`, 0 failures; `C1RuleB` 19,444 instances, 0 failures; the source `SVk q` 19,928 of 19,928.
- How the reduction works: the flow induction of the order side (`flow_sib2`, `flow_top2` in `V3FlowG2.lean`) is stated for arbitrary predicates `SV`, `SA` on the columns; it walks from the source `q` (a changed `v` with `CL T q = []`) to `r` and returns `SA r`. `bumpC1Star_of_rules` follows `c1_strict_of_rules` (`V3C1Src.lean`) with `SV = SVk`, `SA = SAk`.
  - Source: `v_M(q) = V + ω^(S+1)` (`AQN.qn_vq_eq`), `v_T(q) = s′` (`c_vqP_of_un`), and `fsD(V + ω^(S+1), k) < shf^k(s′)` (`fsD_lt_tqN'`, `V3ALbBTerm.lean`).
  - Upgrade rule: if `i` upgrades to `j`, then `v(i) = v(j)` in `M` (`v_upg_eq`) and in `T` (`v_upg_takeG`), so `SVk j` gives `SVk i`.
  - `upg M r` is not a high child of `r`: `ruleNR_G`.
- Why `SAk` speaks of the `o` values off `r` and of the argument at `r`: at a high column `d` the shift moves the subscript (`shf^k(v(d)) ≥ v(d)`), so `sh^k(o_T(d))` can be above `o_M(d)` while nothing follows for the arguments. Measured (`../p6_cchain.py`, 1,915 instances of C1): on the changed calls, `fsD(old, k) ≤ f^k(new)` holds at every `o` call (31,148), `v` call (23,120) and at the argument of `r` (7,660); `f^k(new) ≤ old` holds at the `v` calls and at the argument of `r` and fails at 5,652 `o` calls. All changed columns between `r` and `x` are high (13,567).
- What a proof of the two rules needs and what exists. The existing rules of the flow (`ruleC_G`, `ruleB_G` in `V3FlowRulesG.lean`) speak of `τ` alone (`τ` against `sh ∘ τ`). Here two valuations enter. Missing: at the frame of `w`, the inputs other than the chain child have the same value in `M` and in `T` (for `ChgX` there is `chg_off`: equal values outside `ChgX`, and `chg_struct`: a changed `v` sits on a topped column without counted child); the frame of `w` in `T` is the frame in `M` (`cnt_eqNG`).
- Not verified, an idea for the frame step: with `a` the old value of the chain child and `a* = sh^k(new value)`: if `a ≤ a*`, use monotonicity of the frame (for `o` frames on the value `ψ_v(step v pre ·)`, where a larger subscript wins); if `a* < a`, the pair `(a, a*)` is a sandwich and the existing frame lemmas `step_lb`, `omega_lb` apply; then pass from the frame of `M` to the shifted frame by monotonicity in the other inputs. `step` alone is not monotone in the subscript `v` (a larger `v` can switch the trigger off).
- `C1Form` is proved for the whole case C (`c1Form_holds`; it does not use `upg(x − 1) = none`): `CL M r ≠ []` (`t2_qn_struct`); every child of `r` has row 1 at least that of `q` (`sib_le`, and no child of `r` comes after `q`), so the last counted child `c₀` has `v(c₀) ≠ 0`, `o(c₀) ≠ 1`, and the state after it is not `0` and not a successor (`step_ne_z`, `step_not_succ`, `step_not_succ_succ`).
- The rules as statements about terms (`test_rules.py`, random sampling of standard terms up to size 4; `a = ψ_s(y)` the old value of the chain child, `a₂ = ψ_{s₂}(y₂)` its value in the prefix, `V < s₂`, `a₂ ≤ a`, premise `fsD(a, k) < sh^k(a₂)`):
  - TC-o (`V < v`): `fsD(ψ_v(step(v, pre, a)), k) < sh^k(ψ_v(step(v, pre, a₂)))`: 0 failures in 67,781 instances with `y` not a successor, and 0 in 64,705 without that condition.
  - TC-arg (`v = V`): `fsD(step(V, pre, a), k) < sh^k(step(V, pre, a₂))`: 0 failures in 74,450 and in 70,745 instances.
  - TB (`V ≤ A`): `fsD(A + ω^(S + ω^(K + a)), k) < shf^k(A + ω^(S + ω^(K + a₂)))`: 0 failures in 415,242 instances with `y` not a successor and `a ≠ 1`; without that condition it is false (11,441 of 396,600; smallest: `V = 0`, `V′ = 2`, `A = Ω_1`, `S = 1`, `K = 0`, `a = ψ_1(1)`, `a₂ = Ω_1`, `k = 0`).
  - With `≤` in the premise and in the conclusion TB is false at `k = 0` when the premise is an equality (37 of 69,828; `V = 0`, `V′ = ψ_{Ω_{Ω_1}}(0)`, `A = ω`, `S = 1 + 2`, `K = 0`, `a = ψ_1(Ω_1)`, `a₂ = Ω_1`). This is why `SVk`, `SAk` are strict.
- `c1RuleC_of_terms` (proved): the matrix part of `C1RuleC`. `sib_before_unchanged`: if `j` is a child of `w` counted in `T`, no call below an earlier child of `w` changes (a change below such a child enters through an upgrade into the next column after its subtree, `ICC`; that column is a child of `w`, an upgrade target and topped in `T`, `TopC`, so it is not `j`; induction on the distance to `j`). The counted children of `w` are the same in `M` and `T` (`cnt_eqNG`; `q` is uncounted at `r` in both), `v(w)` is unchanged (`TopC`), the earlier counted children are unchanged (`chg_off`), `o_T(j) ≤ o_M(j)` (`PO.le`), `V < v_T(j)` (`high_v`).
- Not verified, what a proof of `C1RuleB` from the term statement TB needs: the row-1 parent of `w` is unchanged (`TopC`: a changed `v` has no `P_1`-child); the children of the other bump children of `w` and the children of `j` before `k′` are unchanged (`sib_before_unchanged` does not apply as it is: it needs the later child to be counted in `T`, and `j` is a bump child; the earlier children of `j` are covered when `k′` is counted at `j` in `T`); the frame of `w` is the same in `M` and `T` (`children_take`); the argument of `o_M(k′)` is not a successor (in the alternative `SAk k′`; TB is false without it), which `SAk` does not carry.
  - Size 5 (300,000 samples, `test_rules_5_300000_5.log`): the three strict statements with the condition on `y`: 0 failures in 51,469, 54,372 and 310,680 instances.
- Probes: `p8_rules.py`, `test_rules.py`. Logs: `p8_rules_all_cap6000.log`, `test_rules_4_600000_3.log`, `test_rules_5_300000_5.log`, `test_rules_nosucc_4_500000_7.log` (without the condition on `y`).
