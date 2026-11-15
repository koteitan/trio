[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-upg-parent

if some `v` call of `D` has the bump term `o(r)`, and `o(P_0 r)` is in `D` and equals `o(r)`, then `r` upgrades to `P_0(r)` (`upgR`, `QnUpgR`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

At a step of type `t = 1` with `P_0(x) ≠ r`: assume there is a column `i < x` with `v(i) ∈ D` and `W_i = o(r)`. Then for `p = P_0(r)`: if `o(p) ∈ D` and `o(p) = o(r)`, then `upg M r = some p` (`QnUpgR M ρ x r`).

`qnUpgR_of_keep` proves `QnUpgR M ρ x r` (without the condition on `i`) from the statement `KeepUpg M ρ` about every frame of `M`, which is the child of this directory.

Lean: the field `upgR` of `QnRes6V3`, `QnUpgR`, `o_eq_parent`, `wcand_grand`, `wcand_unique`, `kids_of_upgR`, `wit_core`, `qnWitV_of_upgR` (`V3AT1QnKids.lean`); `KeepUpg`, `qnUpgR_of_keep`, `hQN_of_keep` (`V3AT1QnKeep.lean`)

## Tree

- 🚨 [keep-upg](keep-upg/README.md) — a frame that keeps the argument of a counted child at the subscript of the column is the frame of a child that upgrades to the column (`KeepUpg`)

## Points

- The notation is in the parent README. A W-candidate is a column `i < x` with `v(i) ∈ D` and `W_i = o(r)` (a candidate without the bad shape).
- This is the only open input of `HQNInputsV3` (besides `HFrameV3`) on a matrix without bad calls at the seed level. It replaces the fields `inn` (the closure claim `TPLoSXIn`), `before` and `kids`.
- What it is used for (`V3AT1QnKids.lean`, all proved from `QnUpgR`):
  - `wcand_grand`: the last child of the bump child of a W-candidate is `r`. The bump grandchild `k` in `D` has `o(k) = o(r)` (`cand_kid_o`, no residual) and `k ≤ r` (`hS3_t1`). If `k < r`, the frames from `k` down to `r` keep the argument `br` (`o_eq_parent`: the other cases of `step_cases` make the last summand of `br` an `o` value of cofinality `ω`), so `o(P_0 r) = o(r)`; by `QnUpgR`, `r` upgrades to `P_0(r)`; an upgrade target is a row-0 child of its row-1 parent with a larger `v` (`upg_facts`, `v_par1_lt`), so the chain has one frame and `k = P_0(r)`; then row 2 of `k` is one above row 2 of its parent, the bump child, which is 1: against `Z2`.
  - `kids_of_upgR`: the field `kids`. `wcand_unique`: there is at most one W-candidate, `P_0(P_0(r))`.
  - `wit_core`: if an `o` call `c′ < r` of `D` has an argument ending with `Ω_A`, `A = o(r)`, and `i` is a bad-shaped W-candidate, then `V_i < A`. Descend along the counted child in `D`. If the frame keeps the argument, the child has the same property. Otherwise the child has value `Ω_A`, no counted child and `v = A`; through upgrades to the next column (`upg_chain_bump`) one reaches a bump call with bump term `A`, which is `i` by uniqueness; no column upgrades to `i` (bad shape), so the child is `i`, and `v(i) = V_i + A = A` gives `V_i < A`. With `WfQnA19.witness_bad` and the climb this is the field `inn`.
- With the residual, a W-candidate `i` has `P_0(r)` = the bump child of `i`, whose row 2 is 1; then "`r` upgrades to `P_0(r)`" is impossible. So at a source with a W-candidate the residual amounts to: not (`o(P_0 r) ∈ D` and `o(P_0 r) = o(r)`); equivalently, the bump grandchild in `D` of a W-candidate is not before `r`.
- Measured (`../probe_wcand.py`, `../probe_wcand_cap6000.log`, the capped sample of the parent README: 119,521 sources): 16,684 W-candidates (10,133 with the bad shape, 6,551 without), at most one per source; at every one `r = i + 2` and the bump grandchildren in `D` are `[r]`. The 6,551 without the bad shape are exactly the sources where `i − 1` upgrades to `i` (an upgrade call of `D` whose value ends with `o(r)`).
- Measured (`../probe_por.py`, `../probe_por_cap6000.log`, the same sample), without the condition on a W-candidate: `o(P_0 r) = o(r)` at 30,542 sources (smallest: `(0,0,0)(1,1,1)(2,1,0)(3,2,0)(4,2,0)`, `r = 2`). At every one of them `r` upgrades to `p = P_0(r)`, `r` is the first counted child of `p`, `P_1(p) = P_0(p)`, row 2 of `p` is 1, `v(p) = v(r)`, and there is no candidate. `v(P_0 r) = v(r)` with `r` a later counted child occurs at 1,615 more sources, and there `o(P_0 r) ≠ o(r)`.
- Measured in the exact form (`../probe_upgr.py`, `../probe_upgr_cap6000.log`, the same sample): of the 119,521 sources, 16,684 have a W-candidate, and at none of them the hypothesis (`o(p) ∈ D` and `o(p) = o(r)`) holds, so the residual as it is asked is vacuous in the sample. Of the 102,837 sources without a W-candidate the hypothesis holds at 30,542, and at every one of them `r` upgrades to `p`. 0 failures. On the first 20,000 matrices of each of the seven sets above 100 MB (`../probe_upgr_big_cap20000.log`, 140,000 matrices, 40,416 sources): 15,230 sources have a W-candidate and the hypothesis holds at none of them; of the 25,186 others the hypothesis holds at 3,098, and `r` upgrades to `p` at every one. 0 failures.
- False without standardness. The evaluator was run on two non-standard matrices (`bms -s` returns 0 for both): `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,0,0)(5,1,0)(6,1,0)` (`i = 1`, `k = 3`, `r = 4`) and `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,1,0)(7,2,0)(8,2,0)` (`i = 6`, `k = 8`, `r = 9`). In both, `i` is a W-candidate with the bad shape, its bump grandchild in `D` is `k = P_0(r)`, `o(k) = o(r)`, `v(k) = v(r)`, and `r` does not upgrade to `k` (`k = (a,b,0)`, `r = (a+1,b,0)`, a child of `r` with row 1 equal to `b + 1`; in the first matrix `v(r) = 0` and `r` does not upgrade, in the second `k` and `r` both upgrade to the column 4 = `(1,1,1)`). So a proof has to use a value invariant or standardness. A third non-standard matrix, `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)(5,1,0)(4,0,0)(5,1,0)(6,1,0)(5,1,0)(6,1,0)` (`i = 1`, `k = P_0(r) = 3`, `r = 6`, `r` is the second counted child of `k` and does not upgrade), satisfies every audited field of the invariant (`keep-upg`), so the fields of `Inv3V3` and the structural fields are not enough.
- The child `keep-upg` is a statement about every frame of every standard matrix, stronger than this lemma; it was measured on all frames of the sample with 0 exceptions (numbers in its README). `qnUpgR_of_keep` is green (`V3AT1QnKeep.lean`). A proof of this lemma in its own form was not attempted: under the hypothesis the frame of `r` at `p` rewrites, keeps the argument, and `v(p) = v(r)`; the field `fc3` of `Inv3V3` excludes the first non-standard matrix above (`v(r) = 0`) but not the second (there `v(k) = v(r)` ends with the bump term of the column 4), so a proof needs more than `fc3`. The case analysis and the structural counts are in the README of the child.
