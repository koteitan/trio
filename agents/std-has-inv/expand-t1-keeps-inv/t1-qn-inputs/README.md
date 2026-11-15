[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t1-qn-inputs

the local inputs of `t = 1`, `q ≠ r` (`HQNInputsV3`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

At a step of type `t = 1` with `P_0(x) ≠ r`, and for `br` with `o_M(r) = ψ_{v(r)}(br)`, the bundle `QnInputsV3 M ρ rk r L d0 br` holds: the seven inputs `inn`, `vlt`, `before`, `kids`, `window`, `rest`, `step` of the `q ≠ r` engine.

`hQN_of_res7` proves it from the frame lemma `HFrameV3` and the narrower bundle `HQNRes7V3`, which has two fields:

- `upgR` (`QnUpgR`), asked only if some `v` call of `D` has the bump term `o(r)`: if `o(P_0 r)` is in `D` and equals `o(r)`, then `r` upgrades to `P_0(r)`;
- `bad`, asked only if there is a bad call at the seed level: the three fields `window`, `rest`, `carry` (the field `vlt` is proved, `bad_vlt`).

The children of this directory are these fields. On a matrix without bad calls at the seed level only `upgR` is left. `upgR` follows from a statement about every frame of a standard matrix (`KeepUpg`, the child of `qn-upg-parent`; `hQN_of_keep`).

Lean: `HQNInputsV3`, `QnInputsV3` (`V3T1V3.lean`); `hQN_of_res`, `HQNResV3`, `QnWit`, `StepT1Carry`, `bad_before`, `climb`, `tpLoSXIn_of_wit`, `stepT1B_of_carry` (`V3AT1QnInn.lean`); `hQN_of_res2`, `qn_setup`, `qn_chain_o_r`, `bad_seed`, `qn_glue`, `qn_chain_fm`, `carry_clean` (`V3AT1QnCarry.lean`); `hQN_of_res3`, `hQN_of_res4`, `QnWitV`, `cand_e2`, `cand_before`, `qnWit_of_V`, `qnWitV_of_A` (`V3AT1QnWit.lean`); `hQN_of_res6`, `HQNRes6V3`, `QnRes6V3`, `QnBadRes`, `QnUpgR`, `cand_kid_o`, `o_eq_parent`, `wcand_grand`, `wcand_unique`, `kids_of_upgR`, `upg_chain_bump`, `wit_core`, `qnWitV_of_upgR`, `rest_clean` (`V3AT1QnKids.lean`); `qnInputs_of_res6`, `qnInputs_of_noCand`, `qnInputs_of_clean`, `expOut1_of_res6` (`V3AT1QnSrc.lean`); namespace `Ytosk.AT1`; `KeepUpg`, `HKeepUpg`, `HQNBadV3`, `qnUpgR_of_keep`, `hQN_of_keep`, `EqUpg`, `HEqUpg`, `qnUpgR_of_eq`, `hQN_of_eq`, `keep_of_eq`, `eq_of_keep` (`V3AT1QnKeep.lean`); `bad_vlt_seed`, `bad_vlt`, `HQNRes7V3`, `HQNBad7V3`, `hQN_of_res7`, `hQN_of_keep7`, `hQN_of_eq7` (`V3AT1QnVlt.lean`)

## Tree

- 🟡 [qn-upg-parent](qn-upg-parent/README.md) — if some `v` call of `D` has the bump term `o(r)`, and `o(P_0 r)` is in `D` and equals `o(r)`, then `r` upgrades to `P_0(r)` (`upgR`, `QnUpgR`)
- 🚨 [qn-bad-calls](qn-bad-calls/README.md) — with a bad call at the seed level: the window summands at a bad call are `◁ A` (`window`)
- 🚨 [qn-closure-frames](qn-closure-frames/README.md) — with a bad call at the seed level: the three conditions at the frames of the closure of the bad calls in `M[n]` (`rest`, `ResT1Bv`)
- 🚨 [qn-carry](qn-carry/README.md) — with a bad call at the seed level: the 8 carried fields and the order of the roots at `M[n]` (`carry`, `StepT1Carry`)

Depends on (not a child): [frame-holds](../../frame-holds/README.md)

## Points

- Notation. `x = r + L` is the last column, `A = o(r) = ψ_μ(br)` with `μ = v(r)`, `seed = o_{M.take x}(r)`, `ζ_m = gamS μ br seed m` (`ζ_0 = seed`, `ζ_{m+1} = ψ_μ(br[ζ_m])`). `V_i = v(P_1(i))`. `W_i = bumpW M ρ i` is the bump term of `i`. `D` is the set of calls that depend on `o(x)` (`DepX M x`).
- A column `i < x` is a bad call at `ζ` (`BadSet M x ρ r ζ i`) if `v(i) ∈ D`, `i` has the bad shape (`BadShape1`: `P_0(i) = P_1(i) = m`, `i` has no counted child, `i` is the last counted child of `m`, no column upgrades to `i`), rows 1 and 2 of `i` are nonzero, `W_i = A`, and some summand `q` of `V_i` lies in the window `A[ζ] ≤ q < A`. The closure of the bad calls is `DepXB M (BadSet …)`.
- The seven fields and the places that use them (read from `V3QNCarrierV3.lean`, `WfQnA13`–`WfQnA18`):

  | Field | Statement | Used by |
  |---|---|---|
  | `inn` | `TPLoSXIn` at every `ζ_m`: a call `c` of `D` where the low-part comparison fails at `ζ_m` and a `TPLoSX` witness `i` exists lies in the closure of the bad calls | `WfQnH3.tplB_of_tpLoSX` (turns the invariant field `tplosx` into the comparison off the closure, for `vlocal_t1_atXB` and `bump_naB`) |
  | `vlt` | at a bad call, `V_i < A` | `WfQnA15.resT1B_of` → `WfQnA3.seed_bad_t1` (the `◁` seed at the bad leaves) |
  | `before` | a bad call is before `r` | `WfQnA17.db_lt_r`, `hrB_of`, `hnest_of` (the closure is before `r`, `o(r)` is off the closure, no nested bad call) |
  | `kids` | the bump grandchildren in `D` of a bad call are at or after `r` | `WfQnA17.hnest_of` |
  | `window` | at a bad call, a summand `q` of `V_i` with `A[ζ_m] ≤ q < A` satisfies `q ◁ A` | `WfQnA15.resT1B_of` → `seed_bad_t1` |
  | `rest` | `ResT1Bv`: three conditions at the frames of the closure, for the true valuation of `M[n]` | `WfQnA15.resT1B_of` → `WfQnA8.ResT1B` → `WfQnA3.engine_t1B` |
  | `step` | `StepT1B PnV3`: the true valuation of `M[n]` has `Inv3V3` (23 fields), given `Inv3V3` at `M[n-1]` and that the valuation is the glue off the closure | `WfQnA8.t1_chainB` (the carried property along `n`) |

- Proved in `V3AT1QnInn.lean` (green, axioms `propext`, `Classical.choice`, `Quot.sound`):
  - `bad_before`: the field `before`, with no open hypothesis. `i = r` is excluded because `v(r) ∉ D` (`not_depX_v_r1`). `r < i` is excluded because the values of `D` after `r` have cofinality `Ω_{μ+1}` (`t1_cof0`), while `v(i) = V_i + A` has the cofinality of `A = ψ_μ(br)`, which is `ω` (`cof br = Ω_{μ+1}` by `hcb_of_cof`).
  - `tpLoSXIn_of_wit`: the field `inn` from `QnWit` (the witness `i` of `TPLoSXIn` is itself a bad call), `before` and `kids`. The closure claim is the lemma `climb`: `x` is a proper row-0 descendant of the bad call `i` (`i < r ≤ k`, and `k` is a grandchild of `i`); a dependency leaves the subtree of `i` only through `o(i) → o(P_0(i))`, and `o(i)` is reached only from `v(i)`, because `i` has no counted child; `i` is not the bump child of its parent, and `i` does not upgrade (row 2 of `i` is nonzero). So every call of `D` outside the subtree of `i` is in the closure.
  - `stepT1B_of_carry`: the field `step` from `StepT1Carry` (the 8 fields of `CarryV3` and `RootP` at `M[n]`) and `HFrameV3`. `cons`, `good` are hypotheses of the step; `rank` is `rk_gexp_t1`; `rootS` is `rootS_of_good`; the 8 frame fields and `tp1`, `tp1w` come from `HFrameV3` because `M[n]` is standard (`frameAtN_of_glob`).
  - `hQN_of_res`: `HFrameV3 → HQNResV3 → HQNInputsV3`.
- Proved in `V3AT1QnCarry.lean` (green, same axioms): the field `carry` when there is no bad call at the seed level `ζ_0`.
  - `qn_setup`: the hole data of the old engine (`HoleData`) from the step context alone (`WfQnH3.hole0`, `hcb_of_cof`, `base_seed`, `seedOK_of_lhd_top`).
  - `qn_chain_o_r`: every valuation of `M[n]` has `o(r) = ζ_{n-1}`, `v(r) = v_M(r)` and `Good3`. The step `StepT1B` does not give these, so the engine `t1_main_vlocSX3` is run a second time with this statement as the carried property; `o(r)` is off the closure (`hrB_of`), so it is the glue value `fsD(o(r), ζ_{n-2}) = ζ_{n-1}`; the uniqueness of the valuation (`cons_unique`) transfers the result to any valuation.
  - `bad_seed`: a bad call at `ζ_m` is a bad call at `ζ_0` (the window `[A[ζ], A)` shrinks when the index grows: `fsD_mono_eta`, `gamS_mono`). So without bad calls at the seed the closure is empty at every level, and the valuation of `M[n]` is the glue `glueZ` of the old engine at every column (`qn_glue`).
  - `qn_chain_fm`: `FrameMapT1` for every valuation of `M[n]` (a third engine run; base `frameMapT1_takeG3`, whose two hypotheses are vacuous for `q ≠ r`).
  - `carry_clean`: on the glue the old producers apply (`expStep_frameClosed_t1S`, `expStep_frameOT_t1`, `expStep_bumpDec_t1`, `expStep_rootP_t1`, `G.expStep_ph3c_t1S`, `G.expStep_fc3_t1S`, `expStep_frameMapT1` with `vsmallRAll_of_mapT1`, `expStep_vsmallFS`), and the 9 conjuncts pass to the valuation by congruence. The residual `VSFRes` of `expStep_vsmallFS` is `vsf_frameS` with `PassRootRes`, which is a theorem at a standard matrix (`passRootRes_of_S1`, `s1Std`). No residual is left in this case.
  - `hQN_of_res2`: `HFrameV3 → HQNRes2V3 → HQNInputsV3`.
- Proved in `V3AT1QnWit.lean` (green, same axioms): the witness residual `QnWit` in a local form.
  - `cand_e2`: a candidate is a bump column (row 2 nonzero); otherwise it upgrades to `i + 1`, is a leaf, and its bump term is `ω`, while `cof br = Ω_{μ+1}`. `cand_before`: a candidate lies before `r` (the proof of `bad_before` uses neither the window nor the bad shape).
  - `qnWit_of_V`: `QnWit` from `QnWitV` ("at a witness, `V_i < A`"), by `WfQnA19.witness_bad`.
  - `qnWitV_of_A`: `QnWitV` holds when `c = P_0(i)`: the subscript `s` of `o(c)` is then `V_i`, and `s < a = A` because the argument of `o(c)` has no part below `Ω_{s+1}` and ends with `Ω_a` (`last_ge_of_lo_z`). The residual `QnWitA` is `QnWitV` at the proper ancestors `c` of `P_0(i)`.
  - `hQN_of_res4`: `HFrameV3 → HQNRes4V3 → HQNInputsV3`.
- Proved in `V3AT1QnKids.lean` (green, same axioms): the fields `inn` and `kids` from the single residual `QnUpgR`, and the field `rest` without bad calls at the seed.
  - `cand_kid_o`: if the bump term of `i` is `o(r)`, the last child `k` of the bump child of `i` has `o(k) = o(r)`. `o(r) = ψ_μ(br)` is a fixed point of `ω^·` (`seed_fix`; every summand of `br` is `≥ Ω_{μ+1}`, `allGe_of_cof_big`), `ω^·` is strictly increasing on standard terms (`omega_lt_omega`), and a sum that is a single term is its last summand.
  - `o_eq_parent`, `wcand_grand`, `wcand_unique`, `kids_of_upgR`, `upg_chain_bump`, `wit_core`, `qnWitV_of_upgR`: see `qn-upg-parent`.
  - `rest_clean`: without bad calls at the seed the closure is empty at every level, so `rest` is vacuous.
  - `hQN_of_res6`: `HFrameV3 → HQNRes6V3 → HQNInputsV3`.
- Proved in `V3AT1QnSrc.lean` (green, same axioms): the same statements at one source. `qnInputs_of_noCand`: if no `v` call of `D` has the bump term `o(r)`, `QnInputsV3` holds at the source from `HFrameV3` alone. `qnInputs_of_clean`: without bad calls at the seed, from `HFrameV3` and `QnUpgR`. `expOut1_of_res6`: the step `ExpOutV3 1` from `HFrameV3`, `HQRInputsStepV3` and `HQNRes6V3`.
- Proved in `V3AT1QnKeep.lean` (green, same axioms): `qnUpgR_of_keep`: `QnUpgR` from `KeepUpg` (a counted child `c` of `i` with `o(c) = ψ_{v(i)}(y)`, `y ≠ 0`, the state before `c` below `y`, and no summand of `y` below `Ω_{v(i)+1}` upgrades to `i`). `hQN_of_keep`: `HFrameV3 → HKeepUpg → HQNBadV3 → HQNInputsV3`, where `HQNBadV3` is the field `bad` alone. `qnUpgR_of_eq`, `hQN_of_eq`: the same from `EqUpg` (a counted child with the `o` value of its parent upgrades to it). `keep_of_eq`, `eq_of_keep`: at the last counted child the hypotheses of `KeepUpg` and `EqUpg` are the same. `KeepUpg` and `EqUpg` are stronger than `upgR`; their measurement on all frames (0 exceptions) and a non-standard matrix that satisfies the audited invariants and violates them are in `qn-upg-parent/keep-upg`.
- Proved in `V3AT1QnVlt.lean` (green, same axioms): the field `vlt`, with no open hypothesis (`bad_vlt`). The invariant field `tplosx` is applied at the column `m = P_0(i)` of a bad call `i`: `o(i) = Ω_{v(i)}` and `i` is the last counted child of `m`, so the argument of `o(m)` ends with `Ω_a`, `a = v(i) = V_i + A`, and has no part below `Ω_{v(m)+1}`. The first alternative of `tplosx` says `a[seed] > v(m)`; it fails because the window summand `q` of `V_i = v(m)` gives `a[seed] ≤ v(m)` (`add_prefix`, `fsD_app`). The second alternative says that `a` is the bump term `A`, so `V_i + A = A` and `V_i < A` (`lt_of_add_absorb`). `hQN_of_res7`: `HFrameV3 → HQNRes7V3 → HQNInputsV3`; `hQN_of_keep7`, `hQN_of_eq7`: the same with `HKeepUpg` or `HEqUpg` in place of the field `upgR`.
- Measured before this run, all 86 sets (83 non-empty, 19,687,193 matrices, 4,384,740 sources with `q ≠ r`, `n = 2, 3`; `tmp/codex/inv3v3_frame_qn_full_20261101.jsonl`, probe `tmp/codex/inv3v3_frame_qn_audit_20261101.py`), 0 failures in every field: `before`, `kids`, `vlt`, `window` 173,021 bad calls each; `inn` 346,042 witness pairs; `rest` 304,711 instances of the first condition, 676,252 of the second, 0 of the third (its antecedent never holds); `step` each of the 23 fields of `Inv3V3` at `M[n]` (for example `vs` 304,387,097, `vra` 227,180,790, `rootP` 8,769,480).
- Bad calls occur only in the three grafted sets `graftQ1`, `graftQ2`, `graftQ3` (397 + 18,496 + 154,128 = 173,021 instances). In the other 80 non-empty sets there is no bad call and no witness pair: there the fields `vlt`, `kids`, `window` are vacuous, `before`, `rest` and `step` are proved (`bad_before`, `rest_clean`, `carry_clean`), and `inn` says that no witness pair exists (it follows from the residual `upgR`).
- The three cases of a source, with their numbers in the capped sample of this run (119,521 sources; `probe_wcand_cap6000.log`, `probe_vsf_cap6000.log`):
  - no `v` call of `D` has the bump term `o(r)`: 102,837 sources. `HQNInputsV3` follows from `HFrameV3` alone;
  - such a call exists (there is at most one) and there is no bad call at the seed: 13,251 sources. The residual `upgR` is needed;
  - there is a bad call at the seed: 3,433 sources, all in `graftQ1`, `graftQ2`. The three fields of `bad` are needed as well.
- Measured in this run (`probe_bad.py`, `probe_cand.py`, `probe_wit.py`; logs `*_cap6000.log`: the first 6,000 matrices of each of the 79 sets below 100 MB, 352,927 matrices, 119,521 sources):
  - A candidate is a column `i < x` with `v(i) ∈ D`, the bad shape and `W_i = A` (no window condition). 10,133 candidates, in 42 of the sets. At every candidate: row 2 of `i` is nonzero; `r = i + 2`; `i + 1` is the bump child of `i`; `r` is the only bump grandchild of `i` in `D`.
  - 5,620 bad calls (all in `graftQ1`, `graftQ2`). At every bad call: it is the only bad call of the matrix; `V_i` is a single summand; the window contains exactly this summand; `V_i < A`; `V_i ◁ A`.
  - `QnWit`: 11,240 witness pairs, the witness is a bad call in all of them. On the whole of `graftQ1`, `graftQ2`, `graftQ3` (249,554 matrices, `probe_wit_graftQ12_full.log`, `probe_wit_graftQ3_full.log`): 346,042 witness pairs (the same number as in the audit), the witness is a bad call and `V_i < A` in all; half of the pairs have `c = P_0(i)`, the other half `c` a proper ancestor of `P_0(i)` with `v(c) = v(P_0(i))`.
- False forms (measured, `probe_cand_cap6000.log`):
  - "`V_i < A` at every candidate" is false: 330 of 10,133 candidates. Smallest: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,0,0)(7,1,1)(8,1,1)(9,0,0)(10,1,1)(11,1,0)(12,1,0)(13,0,0)(10,0,0)(2,1,0)(3,2,1)(4,2,1)(5,0,0)(6,1,1)(7,1,0)(8,1,0)`, `i = 19`, `r = 21`. So `vlt` needs the window condition, and `QnWit` cannot be replaced by a statement about all candidates.
  - "every summand `q < A` of `V_i` satisfies `q ◁ A`, at every candidate" is false: 3,183 of 11,786 summands. Smallest: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,0)`, `i = 6`, `r = 8`.
- Check of the case without bad calls (`probe_vsf.py`, `probe_vsf_cap6000.log`, the same capped sample): 116,088 sources without a bad call at the seed and 3,433 with one (all in `graftQ1`, `graftQ2`). The condition of `VSmallF` at the changed `D` children (the old residual `VSFRes`, now proved in the first case) holds in all 301,194 + 16,496 frame instances.
- The step `StepT1B` gives the agreement with the glue only off the closure; it gives neither `o_{M[n-1]}(r) = ζ_{n-2}` nor `Good3` of an arbitrary valuation. These are obtained by running the engine again with another carried property (`qn_chain_o_r`). The same device can supply other facts about the canonical valuations to a step.
