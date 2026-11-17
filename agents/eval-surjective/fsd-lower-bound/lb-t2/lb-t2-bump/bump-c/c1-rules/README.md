[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-rules

case C1: the two frame rules of the flow, with the relation for every `k` (`C1RuleCA`, `C1RuleBA`)

Status: 🚨 open

## Lemma

Case C1 of class bump at a `t = 2` step of a standard `M` with last column `x`: `q = P_0(x) ≠ r = P_2(x)`, `q` is not the last counted child of `r`, `upg(x − 1) = none`. Let `ρ` be the valuation of `M`, `τ` the valuation of `T = M.take x`, `V = v(r)`, `s′ = V + ω^S` (`qnS`; `S` is `1` plus the bump terms of `q` before `x`), `sh = sh V s′`, `shf = shf V s′`. For a column `d` and `k`:

- `SVk d`: `fsD(v_M(d), k) < shf^k(v_T(d))`,
- `SAk d`: `fsD(o_M(d), k) < sh^k(o_T(d))` for `d ≠ r`; for `d = r`: `fsD(X_M, k) < sh^k(X_1)`, with `X_M`, `X_1` the arguments of `o_M(r)`, `o_T(r)`.

Two rules:

- `C1RuleC` (the last counted child): if `j < x` is a child of `w < x`, counted in `T`, no later child `< x` of `w` is counted in `T`, `j` is high (`HighD M r j`), and (`v(j)` changes, `SVk j`, `CL T j = []`) or (`o(j)` changes, `SAk j`), then `SAk w`.
- `C1RuleB` (the last bump child): if `w < x` is high, `w ≠ q`, `j ≠ q` is the last bump child of `w` among its children `< x`, `k′` is the last child of `j`, `k′` is high, and the same alternative holds at `k′`, then `SVk w`.

"Changes" is the set `ChgX M x` of `V3Chg.lean`. `bumpC1Star_of_rules` proves `BumpC1Star` from the two rules and `C1Form` (`X_M ≠ 0`, `X_M` not a successor), which is proved (`c1Form_holds`).

The open statements are the two rules with the relation for every `k` at once: `C1RuleCA`, `C1RuleBA` are `C1RuleC`, `C1RuleB` with `SVall d` (`∀ k, SVk d`) and `SAall d` (`∀ k, SAk d`) in place of `SVk`, `SAk`. They follow from `C1RuleC`, `C1RuleB` (`c1RuleCA_of`, `c1RuleBA_of`), and they give `BumpC1Star` (`bumpC1Star_of_rulesA`).

Lean: `ALbB.SVk`, `ALbB.SAk`, `ALbB.C1RuleC`, `ALbB.C1RuleB`, `ALbB.C1Form`, `ALbB.bumpC1Star_of_rules` (`V3ALbBFlow.lean`); `ALbB.c1Form_holds`, `ALbB.hCntRoot2Bump_of_leaves3` (`V3ALbBForm.lean`); `ALbB.FrameC`, `ALbB.sib_before_unchanged`, `ALbB.c1RuleC_frame` (`V3ALbBRuleC.lean`); `ALbB.SVall`, `ALbB.SAall`, `ALbB.C1RuleCA`, `ALbB.C1RuleBA`, `ALbB.c1RuleCA_of`, `ALbB.c1RuleBA_of`, `ALbB.bumpC1Star_of_rulesA`, `ALbB.hCntRoot2Bump_of_leavesA` (`V3ALbBFlowA.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- On the grafted family (2026-11-17, plan step 3; `agents/std-has-inv/probe_others_graft.py` with `p8_rules.py`, `surj_graft.log` in `agents/std-has-inv`): `RuleB` 23,584 instances, `RuleC` 47,684, 0 failures.
- Measured with the strict predicates (`p8_rules.py`, `k = 0 … 3`, the set `ChgX` computed as the closure of its Lean definition), the 80 sets below 100 MB capped at 6,000 each (`p8_rules_all_cap6000.log`): 4,982 instances of C1; `C1RuleC` 21,004 instances with `w ≠ r` and 19,928 with `w = r`, 0 failures; `C1RuleB` 19,444 instances, 0 failures; the source `SVk q` 19,928 of 19,928.
- The measurements below are for the rules with one `k` (`C1RuleC`, `C1RuleB`); they imply the rules for every `k`. The rules for every `k` are the ones to prove: their premise is stronger. The counterexamples to the term form with one `k` violate the premise at `k = 0`; with the premise for `k = 0 … 4` the term form of the rule of the last counted child has no counterexample in the family of `cex_term.py` (12 instances) and in random sampling up to size 5 (13,229 and 12,510 instances; `test_allk.py`, `test_allk_5_300000_9.log`). Larger terms were not tested.
- How the reduction works: the flow induction of the order side (`flow_sib2`, `flow_top2` in `V3FlowG2.lean`) is stated for arbitrary predicates `SV`, `SA` on the columns; it walks from the source `q` (a changed `v` with `CL T q = []`) to `r` and returns `SA r`. `bumpC1Star_of_rules` follows `c1_strict_of_rules` (`V3C1Src.lean`) with `SV = SVk`, `SA = SAk`.
  - Source: `v_M(q) = V + ω^(S+1)` (`AQN.qn_vq_eq`), `v_T(q) = s′` (`c_vqP_of_un`), and `fsD(V + ω^(S+1), k) < shf^k(s′)` (`fsD_lt_tqN'`, `V3ALbBTerm.lean`).
  - Upgrade rule: if `i` upgrades to `j`, then `v(i) = v(j)` in `M` (`v_upg_eq`) and in `T` (`v_upg_takeG`), so `SVk j` gives `SVk i`.
  - `upg M r` is not a high child of `r`: `ruleNR_G`.
- Why `SAk` speaks of the `o` values off `r` and of the argument at `r`: at a high column `d` the shift moves the subscript (`shf^k(v(d)) ≥ v(d)`), so `sh^k(o_T(d))` can be above `o_M(d)` while nothing follows for the arguments. Measured (`../p6_cchain.py`, 1,915 instances of C1): on the changed calls, `fsD(old, k) ≤ f^k(new)` holds at every `o` call (31,148), `v` call (23,120) and at the argument of `r` (7,660); `f^k(new) ≤ old` holds at the `v` calls and at the argument of `r` and fails at 5,652 `o` calls. All changed columns between `r` and `x` are high (13,567).
- What a proof of the two rules needs and what exists. The existing rules of the flow (`ruleC_G`, `ruleB_G` in `V3FlowRulesG.lean`) speak of `τ` alone (`τ` against `sh ∘ τ`). Here two valuations enter. Missing: at the frame of `w`, the inputs other than the chain child have the same value in `M` and in `T` (for `ChgX` there is `chg_off`: equal values outside `ChgX`, and `chg_struct`: a changed `v` sits on a topped column without counted child); the frame of `w` in `T` is the frame in `M` (`cnt_eqNG`).
- Not verified, an idea for the frame step: with `a` the old value of the chain child and `a* = sh^k(new value)`: if `a ≤ a*`, use monotonicity of the frame (for `o` frames on the value `ψ_v(step v pre ·)`, where a larger subscript wins); if `a* < a`, the pair `(a, a*)` is a sandwich and the existing frame lemmas `step_lb`, `omega_lb` apply; then pass from the frame of `M` to the shifted frame by monotonicity in the other inputs. `step` alone is not monotone in the subscript `v` (a larger `v` can switch the trigger off). By the false form below, this cannot be carried out from `FrameC` alone: in the counterexample `a < a*`, and the frame is not monotone in the value of the child (the old child triggers, the new one does not).
- `C1Form` is proved for the whole case C (`c1Form_holds`; it does not use `upg(x − 1) = none`): `CL M r ≠ []` (`t2_qn_struct`); every child of `r` has row 1 at least that of `q` (`sib_le`, and no child of `r` comes after `q`), so the last counted child `c₀` has `v(c₀) ≠ 0`, `o(c₀) ≠ 1`, and the state after it is not `0` and not a successor (`step_ne_z`, `step_not_succ`, `step_not_succ_succ`).
- The rules as statements about terms hold on small terms only (`test_rules.py`, random sampling of standard terms up to size 4; `a = ψ_s(y)` the old value of the chain child, `a₂ = ψ_{s₂}(y₂)` its value in the prefix, `V < s₂`, `a₂ ≤ a`, premise `fsD(a, k) < sh^k(a₂)`):
  - TC-o (`V < v`): `fsD(ψ_v(step(v, pre, a)), k) < sh^k(ψ_v(step(v, pre, a₂)))`: 0 failures in 67,781 instances with `y` not a successor, and 0 in 64,705 without that condition.
  - TC-arg (`v = V`): `fsD(step(V, pre, a), k) < sh^k(step(V, pre, a₂))`: 0 failures in 74,450 and in 70,745 instances.
  - TB (`V ≤ A`): `fsD(A + ω^(S + ω^(K + a)), k) < shf^k(A + ω^(S + ω^(K + a₂)))`: 0 failures in 415,242 instances with `y` not a successor and `a ≠ 1`; without that condition it is false (11,441 of 396,600; smallest: `V = 0`, `V′ = 2`, `A = Ω_1`, `S = 1`, `K = 0`, `a = ψ_1(1)`, `a₂ = Ω_1`, `k = 0`).
  - With `≤` in the premise and in the conclusion TB is false at `k = 0` when the premise is an equality (37 of 69,828; `V = 0`, `V′ = ψ_{Ω_{Ω_1}}(0)`, `A = ω`, `S = 1 + 2`, `K = 0`, `a = ψ_1(Ω_1)`, `a₂ = Ω_1`). This is why `SVk`, `SAk` are strict.
- `c1RuleC_frame` (proved): the matrix part of `C1RuleC`. Under the premises of the rule, `v_T(w) = v_M(w) = v`, the arguments of `o_M(w)` and `o_T(w)` are `step(v, pre, a)` and `step(v, pre, a₂)` with the same `pre`, where `a = o_M(j) = ψ_s(y)`, `a₂ = o_T(j) = ψ_{s₂}(y₂)`, and `FrameC` holds: `V < s₂`, `a₂ ≤ a`, `fsD(a, k) < sh^k(a₂)`, with the standard-form facts. Ingredients: `sib_before_unchanged` (if `j` is a child of `w` counted in `T`, no call below an earlier child of `w` changes: a change below such a child enters through an upgrade into the next column after its subtree, `ICC`; that column is a child of `w`, an upgrade target and topped in `T`, `TopC`, so it is not `j`; induction on the distance to `j`); the counted children of `w` are the same in `M` and `T` (`cnt_eqNG`; `q` is uncounted at `r` in both); `v(w)` is unchanged (`TopC`); the earlier counted children are unchanged (`chg_off`); `o_T(j) ≤ o_M(j)` (`PO.le`); `V < v_T(j)` (`high_v`).
- **False form: the rule of the last counted child as a statement about terms.** `FrameC` does not imply the conclusion of the rule. Counterexamples in standard form (`cex_term.py`, `cex_term.log`; 152 in a small hand-made family): `V = 0`, `V′ = 1`, `pre = 0`, `a = ψ_1(Ω_{ω^2})`, `a₂ = Ω_1`, `k = 1`: `fsD(a, 1) < sh(a₂) = Ω_2`, but the old frame triggers, its argument is `Ω_{ω^2}` with `fsD(Ω_{ω^2}, 1) = Ω_ω`, and `sh(step(0, 0, Ω_1)) = Ω_2 < Ω_ω`. Here `a` has size 6; the random sampling up to size 5 (next point) found nothing. The side condition `y = y₂ = 0` or `s₂ = s` does not help (it holds in the counterexample). So a proof of `C1RuleC` needs more of the relation between `a` and `a₂` than `FrameC`: on the chain they are the same context around the changed leaf. An earlier Lean reduction of `C1RuleC` to these term statements was removed.
- Not verified, what a proof of `C1RuleB` from the term statement TB needs: the row-1 parent of `w` is unchanged (`TopC`: a changed `v` has no `P_1`-child); the children of the other bump children of `w` and the children of `j` before `k′` are unchanged (`sib_before_unchanged` does not apply as it is: it needs the later child to be counted in `T`, and `j` is a bump child; the earlier children of `j` are covered when `k′` is counted at `j` in `T`); the frame of `w` is the same in `M` and `T` (`children_take`); the argument of `o_M(k′)` is not a successor (in the alternative `SAk k′`; TB is false without it), which `SAk` does not carry.
  - Size 5 (300,000 samples, `test_rules_5_300000_5.log`): the three strict statements with the condition on `y`: 0 failures in 51,469, 54,372 and 310,680 instances.
- Measured on the 6 sets above 100 MB, 100,000 sampled matrices each (`p8_rules_big_cap100000.log`): 4,657 instances of C1; `C1RuleC` 23,300 instances with `w ≠ r` and 18,628 with `w = r`; `C1RuleB` 22,640; the source 18,628; 0 failures.
- Probes: `p8_rules.py`, `test_rules.py`, `cex_term.py`. Logs: `p8_rules_all_cap6000.log`, `test_rules_4_600000_3.log`, `test_rules_5_300000_5.log`, `test_rules_nosucc_4_500000_7.log` (without the condition on `y`).
