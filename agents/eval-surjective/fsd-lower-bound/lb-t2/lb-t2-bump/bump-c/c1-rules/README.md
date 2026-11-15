[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-rules

case C1: the argument of `o_A(r)` is not a successor, and the two frame rules of the flow (`C1Form`, `C1RuleC`, `C1RuleB`)

Status: 🚨 open

## Lemma

Case C1 of class bump at a `t = 2` step of a standard `M` with last column `x`: `q = P_0(x) ≠ r = P_2(x)`, `q` is not the last counted child of `r`, `upg(x − 1) = none`. Let `ρ` be the valuation of `M`, `τ` the valuation of `T = M.take x`, `V = v(r)`, `s′ = V + ω^S` (`qnS`; `S` is `1` plus the bump terms of `q` before `x`), `sh = sh V s′`, `shf = shf V s′`. For a column `d` and `k`:

- `SVk d`: `fsD(v_M(d), k) ≤ shf^k(v_T(d))`,
- `SAk d`: `fsD(o_M(d), k) ≤ sh^k(o_T(d))` for `d ≠ r`; for `d = r`: `fsD(X_M, k) ≤ sh^k(X_1)`, with `X_M`, `X_1` the arguments of `o_M(r)`, `o_T(r)`.

Three statements:

- `C1Form`: `X_M ≠ 0` and `X_M` is not a successor.
- `C1RuleC` (the last counted child): if `j < x` is a child of `w < x`, counted in `T`, no later child `< x` of `w` is counted in `T`, `j` is high (`HighD M r j`), and (`v(j)` changes, `SVk j`, `CL T j = []`) or (`o(j)` changes, `SAk j`), then `SAk w`.
- `C1RuleB` (the last bump child): if `w < x` is high, `w ≠ q`, `j ≠ q` is the last bump child of `w` among its children `< x`, `k′` is the last child of `j`, `k′` is high, and the same alternative holds at `k′`, then `SVk w`.

"Changes" is the set `ChgX M x` of `V3Chg.lean`. `bumpC1Star_of_rules` proves `BumpC1Star` from the three statements.

Lean: `ALbB.SVk`, `ALbB.SAk`, `ALbB.C1Form`, `ALbB.C1RuleC`, `ALbB.C1RuleB`, `ALbB.bumpC1Star_of_rules` (`V3ALbBFlow.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Measured (`p8_rules.py`, `k = 0 … 3`, the set `ChgX` computed as the closure of its Lean definition), the 80 sets below 100 MB capped at 6,000 each (`p8_rules_all_cap6000.log`): 4,982 instances of C1; `C1Form` 4,982 of 4,982; `C1RuleC` 21,004 instances with `w ≠ r` and 19,928 with `w = r`, 0 failures; `C1RuleB` 19,444 instances, 0 failures; the source `SVk q` 19,928 of 19,928.
- How the reduction works: the flow induction of the order side (`flow_sib2`, `flow_top2` in `V3FlowG2.lean`) is stated for arbitrary predicates `SV`, `SA` on the columns; it walks from the source `q` (a changed `v` with `CL T q = []`) to `r` and returns `SA r`. `bumpC1Star_of_rules` follows `c1_strict_of_rules` (`V3C1Src.lean`) with `SV = SVk`, `SA = SAk`.
  - Source: `v_M(q) = V + ω^(S+1)` (`AQN.qn_vq_eq`), `v_T(q) = s′` (`c_vqP_of_un`), and `fsD(V + ω^(S+1), k) < shf^k(s′)` (`fsD_lt_tqN'`, `V3ALbBTerm.lean`).
  - Upgrade rule: if `i` upgrades to `j`, then `v(i) = v(j)` in `M` (`v_upg_eq`) and in `T` (`v_upg_takeG`), so `SVk j` gives `SVk i`.
  - `upg M r` is not a high child of `r`: `ruleNR_G`.
- Why `SAk` speaks of the `o` values off `r` and of the argument at `r`: at a high column `d` the shift moves the subscript (`shf^k(v(d)) ≥ v(d)`), so `sh^k(o_T(d))` can be above `o_M(d)` while nothing follows for the arguments. Measured (`../p6_cchain.py`, 1,915 instances of C1): on the changed calls, `fsD(old, k) ≤ f^k(new)` holds at every `o` call (31,148), `v` call (23,120) and at the argument of `r` (7,660); `f^k(new) ≤ old` holds at the `v` calls and at the argument of `r` and fails at 5,652 `o` calls. All changed columns between `r` and `x` are high (13,567).
- What a proof of the two rules needs and what exists. The existing rules of the flow (`ruleC_G`, `ruleB_G` in `V3FlowRulesG.lean`) speak of `τ` alone (`τ` against `sh ∘ τ`). Here two valuations enter. Missing: at the frame of `w`, the inputs other than the chain child have the same value in `M` and in `T` (for `ChgX` there is `chg_off`: equal values outside `ChgX`, and `chg_struct`: a changed `v` sits on a topped column without counted child); the frame of `w` in `T` is the frame in `M` (`cnt_eqNG`).
- Not verified, an idea for the frame step: with `a` the old value of the chain child and `a* = sh^k(new value)`: if `a ≤ a*`, use monotonicity of the frame (for `o` frames on the value `ψ_v(step v pre ·)`, where a larger subscript wins); if `a* < a`, the pair `(a, a*)` is a sandwich and the existing frame lemmas `step_lb`, `omega_lb` apply; then pass from the frame of `M` to the shifted frame by monotonicity in the other inputs. `step` alone is not monotone in the subscript `v` (a larger `v` can switch the trigger off).
- `C1Form`: `X_M ≠ 0` follows from `CL M r ≠ []` (`t2_qn_struct`). "Not a successor" needs that the value of the last counted child of `r` is not `1`; not attempted.
- Probe: `p8_rules.py`. Logs: `p8_rules_all_cap1000.log`, `p8_rules_all_cap6000.log`.
