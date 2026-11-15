[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t2-below

the seed columns of `M[n]` before `x` (`T2BelowAtV3U2`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

At a step of type `t = 2`, for `n ≥ 2` (with `Good3` of `M[m]` for `1 ≤ m < n`), every valuation `σ` of `N = M[n]` whose values at the columns `≥ x` are in standard form:

1. at the seed column `p`: `RClaimU U ρ σ p` for every set `U` of path levels of `p`, and `REr X X′` when the argument of `o(p)` changes from `X` to `X′`,
2. at the seed column `p`: `o_N(p) ◁ o_M(p)`, `o_N(p)` is in standard form, and the values of the counted children of `p` in `N` do not increase from left to right,
3. if `q = P_0(x) ≠ r`: `o_N(q)` is in standard form, and the values of the counted children of `q` in `N` do not increase from left to right,
4. `AbsWNxU M N x ρ σ` and `NotBumpKidXU M N x ρ σ` (as in `t0-absorb`).

Proved from the two children below: `t2Below_of_seedI_absW` has exactly the type of the hypothesis `hBXU2` of `translation_order_res30`, and takes `T2AtV3 T2BelowSeedAtI` and `T2AtV3 T2BelowAbsAtW` (`draft_fit.lean` checks that it fits that hypothesis).

Lean: `T2BelowAtV3U2`, `T2BelowResXU2` (`V3T2BelowNarrow.lean`), `T2Seed` (`V3ExpT2BA.lean`), `good_below_of` (`V3ExpT2BX.lean`); `q_group` (`V3ABlwQ.lean`), `t2Below_of_seed_abs` (`V3ABlwSplit.lean`), `seed_dec_notC` (`V3ABlwDec.lean`), `rclaimU_vacuous` (`V3ABlwRw.lean`), `seedFactsD_of_rel` (`V3ABlwRel.lean`), `absAt_of_not_lt` (`V3ABlwAbs.lean`), `seedRel_sv` (`V3ABlwSV.lean`), `hiAt_of_rer`, `svClosed_of_core` (`V3ABlwCore.lean`), `core_of_fs` (`V3ABlwFs.lean`), `seedRelN_of_fs` (`V3ABlwFsN.lean`), `svFs_of_2`, `t2Below_of_seedI_absW` (`V3ABlwFs2.lean`)

## Tree

- 🚨 [t2-seed-facts](t2-seed-facts/README.md) — at the seed `r` of every `M[n]`: the relation `SeedRelN` between the arguments of `o_M(r)` and `o_N(r)` (in the case sv the base and the shift of a fundamental sequence, `SVFs2`); in the case C also the decrease of the counted children of `r` (`T2BelowSeedAtI`)
- 🚨 [t2-absorb](t2-absorb/README.md) — the absorption input of `t = 2` with `bnd = x`, at the columns whose bump term goes down (`T2BelowAbsAtW`)

## Points

- The seed `p` is always `r` (`par0_q_t2`; `seed_eq_r` in `V3ABlwSplit.lean`). The four groups are independent conjuncts.
- Users of the fields. The bundle is taken apart in two places: `t2BelowXS_V3U` (`V3T2BelowV3U.lean`, the columns before `x`) and `t2_rootV3U` (`V3T2RootV3U.lean`, the descent of the root). Both hand the fields to the engines of `WfT2X3U.lean` and `WfT2R*U.lean` (`t2_qr_belowXU`, `t2_sv_belowXU`, `t2_qn_belowXU`, `t2_qr_rootXU`, `t2_sv_rootXU`, and the one for qn): group 1 as `T2HardA` (`T2HardA.seed` gives the base of `RClaimU` for the engine `deps_lhd_otXU`, `T2HardA.re` uses `REr`), group 2 as the facts of the seed, group 3 only in the engines for `q ≠ r`, group 4 as `hAbs`, `hNB`. Every other consumer takes the whole bundle (through `t2BelowAtV3U_of`) and passes it to these two.
- Group 3 is proved with no open lemma (`q_group`): `CL_N(q) = [x]` (`C_qframe`), `v_N(x) = v_N(q) = qnS` (`vr_N`, `vq_eq_gexp`, `qnS_vxs`), so `o_N(q) = ψ_s(step s 0 s y)` with `o_N(x) = ψ_s(y)`, which is standard by `step_ot_of_le'`.
- The decrease of the counted children of `r` (third field of group 2) is proved with no open lemma in the cases qr, qn, sv (`seed_dec_notC`): the last counted child of `r` in `N` is `x` or `q`, the earlier ones keep their values (`data_qr`, `data_qn`, `data_sv` of `V3SeedFO.lean`), and the subscript of the last one is below the others (`vx_eq`, `v_x_qr`, `qn_vqlt`, `sv_children_ctxV3`).
- Groups 1 and 2 are reduced to one relation between the arguments of `o_M(r)` and `o_N(r)` (`SeedRel`, `seedFactsD_of_rel`): see `t2-seed-facts`. Group 4 is needed only at the columns whose bump term goes down (`absAt_of_not_lt`): see `t2-absorb`.
- Measurement by field and by case (`probe_fields.py`, `n = 2, 3`): the 79 sets below 100 MB of the 86 with 6000 matrices sampled from each (`fields_small_cap6000.log`: 103,638 steps of type `t = 2`: qr 56,941, qn 31,510, sv 9,186, C1 4,982, C2 1,019; 207,276 instances), and the 7 larger sets with 20000 sampled from each (`fields_big_cap20000.log`: 34,471 steps, 68,942 instances). Every field has 0 failures. `RClaimU` is checked by the sufficient certificate of `tmp/codex/inv3v3_inputs_audit_20261101.py`; no instance is unresolved.
- Relation to another lemma: the same pair `AbsWNxU`, `NotBumpKidXU` with `bnd = r` is the lemma `expand-t0-keeps-inv/t0-absorb`; here `bnd = x`.
- An earlier note (for the case C) records that separating "calls of lower rank than `o(r)`" from the rest would remove the dependence of the columns before `x` on the seed facts, at the cost of a large rewrite of the rank induction. It was not done.
