[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-witness

at a witness of a failing comparison above `P_0(i)`, `V_i < A` (`wita`, `QnWitA`)

Status: 🚨 open

## Lemma

At a step of type `t = 1` with `P_0(x) ≠ r`, `A = o(r) = ψ_μ(br)`, `ζ_m = gamS μ br seed m`, for every `m` (`QnWitA M ρ r μ ζ_m`): let `c`, `i < x` with `o(c) ∈ D`, `v(i) ∈ D`, `i` of the bad shape, `m′ = P_0(i)`, `c` a proper row-0 ancestor of `m′`, `o(c) = ψ_s(y)`, `y` with no part below `Ω_{s+1}`, the last summand of `y` equal to `Ω_a` with `a` not a successor, `OHole a`, `holeLev y = μ`, `a = W_i = A`, `¬ V_i < s`, and `Ω_{a[ζ_m]} < Ω_{s+1}`. Then `V_i < A`.

Lean: the field `wita` of `QnRes4V3`, `QnWitA`, `QnWitV`, `qnWit_of_V`, `qnWitV_of_A` (`V3AT1QnWit.lean`); `QnWit`, `tpLoSXIn_of_wit` (`V3AT1QnInn.lean`); `WfQnH3.TPLoSXIn`; `WfQnA19.witness_bad`

## Tree

No children. This lemma is a leaf.

## Points

- The notation is in the parent README. A pair `(c, i)` with the hypotheses of `TPLoSXIn` (the hypotheses above, with `c` an ancestor of `m′` or `m′` itself) is called a witness pair.
- `wita` is what is left of the field `inn` (the closure claim `TPLoSXIn`) after four proved steps: the climb (`tpLoSXIn_of_wit`: the closure claim from "the witness is a bad call", `before`, `kids`), `witness_bad` (the witness is a bad call if `V_i < A`), `cand_e2` (the witness is a bump column), and the case `c = P_0(i)` (`qnWitV_of_A`: there the subscript `s` of `o(c)` is `V_i`, and `s < a = A` because the argument has no part below `Ω_{s+1}` and ends with `Ω_a`).
- It is the only open input of `HQNInputsV3` (besides `HFrameV3`) on a matrix without bad calls at the seed level. There it says that no witness pair with `c` above `P_0(i)` exists: with `V_i < A` and `A[ζ_m] ≤ s ≤ V_i` the first summand of `V_i` lies in the window (`WfQnA19.win_of_fail`), so `i` would be a bad call.
- Measured (`../probe_wit.py`, `n = 2, 3`): witness pairs occur only in `graftQ1`, `graftQ2`, `graftQ3` (the 86-set audit: 346,042 pairs, 0 elsewhere). On the whole of `graftQ3` (215,650 sources, `../probe_wit_graftQ3_full.log`): 308,256 pairs, `V_i < A` in all; 154,128 with `c = P_0(i)` and 154,128 with `c` a proper ancestor of `P_0(i)`; in every pair of the second kind `v(c) = v(P_0(i))`. The whole of `graftQ1` and `graftQ2` (33,904 sources, `../probe_wit_graftQ12_full.log`): 37,786 pairs, `V_i < A` in all; 18,893 of each kind, and `v(c) = v(P_0(i))` in every pair of the second kind. Together these are the 346,042 pairs of the audit: `wita` has 173,021 instances on the 86 sets and 0 failures.
- So the measured content of `wita` is `v(P_0(i)) ≤ v(c)` at such a pair: the hypothesis gives `v(c) ≤ v(P_0(i))`, and `v(c) < A` holds by the shape of the argument. In the smallest bad call (24 columns, parent README) `c` is the parent of `m′ = P_0(i)`, `m′` upgrades to `c`, and `o(c) = o(m′)`: the same pattern as `o(P_0 r) = o(r)` in `../qn-bad-calls`.
- Candidates with `V_i ≥ A` exist (330 of 10,133 in the capped sample); none of them belongs to a witness pair.
- Route candidate, not written in Lean and not verified. Descend from `c` along the last counted child `cD` (the only counted child in `D`, `hOS_t1`): the argument is `y = step(s, pre, o(cD))` with `o(cD) = ψ_{s1}(y1)`.
  1. Trigger and `y1` with no part below `Ω_{s1+1}`: `y = y1`, so `cD` has the same property with `s ≤ s1 < A`; at `cD = m′` the subscript is `V_i`, hence `V_i < A`.
  2. Trigger and a low part: the last summand of `y` is `o(cD) = Ω_A`, so `y1 = 0`, against the trigger.
  3. No trigger: `o(cD) = Ω_A`, so `v(cD) = A` and `cD` is a `v` call of `D` whose value ends with `A = o(r)`; following the upgrades this gives a bump call `c′ ≠ i` of `D` with `W_{c′} = o(r)` (`c′ = i` is excluded because no column upgrades to `i`).
  The descent stays on the path to `m′` or ends in case 3. Case 3 is excluded if every bump call of `D` with bump term `o(r)` has `r` as its bump grandchild in `D` (then it is `P_0(P_0(r))`, so there is only one). That statement is `kids` without the bad shape and the window; see `../qn-bad-calls` for the route to it.
