[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t0-seeds

the values around `g = P_0(r)` drop by `◁` in `M[n]` (`T0SeedsN`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

At a step of type `t = 0`, for every `n ≥ 2`, every valuation `σ` of `N = M[n]` and `g = P_0(r)`:

- S1: if `r` is a counted child of `g`, then `o_M(g) = ψ_{v(g)}(X)`, `o_N(g) = ψ_{v(g)}(X′)`, `o_N(g)` is in standard form, `o_N(g) ◁ o_M(g)`, and `RClaimU U ρ σ g` for every set of levels `U`,
- S2: if `r` is the bump child of `g` (rows 1 and 2 of `g` are nonzero), then `v_N(g) ◁ v_M(g)`,
- S3: if `g` is the bump child of `p = P_0(g)` (rows 1 and 2 of `p` are nonzero), then `v_N(p) ◁ v_M(p)`.

The hypothesis `hSeeds` of `translation_order_res30`, in exactly its form, is proved by `hSeeds_of_R` from `HDropInputsV3` and the two open children: S1 is proved, and S2, S3 remain only in their exceptional cases. By the finer route (`hSeeds_of_comp`) what is open is: the component forms at the column that lost its upgrade (`T0S2CompW`, `T0S3CompW`) and the absorption at the two seed columns where the drop side fails (`T0SeedAbsGW`, `T0SeedAbsPW`).

Lean: `T0SeedsN` (`V3T0Bad.lean`), `RClaimU` (`V3RelRU.lean`), `T0SeedS2`, `T0SeedS3`, `hSeeds_of_S2_S3` (`V3AT0Seeds.lean`), `hSeeds_of_sums` (`V3AT0S23.lean`), `hSeeds_of_sumsW` (`V3AT0S2W.lean`), `hSeeds_of_R`, `hSeeds_of_weak` (`V3AT0SeedMono.lean`), `hSeeds_of_R2` (`V3AT0SeedR2.lean`), `hSeeds_of_comp` (`V3AT0S2Comp.lean`), `hT0_of_comp` (`V3AT0S3Comp.lean`)

## Tree

- ✅ [s1-node](s1-node/README.md) — S1: `o(g)` drops as a node with `RClaimU` when `r` is a counted child of `g` (`t0_S1_step`)
- 🟡 [s2-weak](s2-weak/README.md) — S2 when a child of `r` changes weakly in `M.take x`, or the drop-side absorption fails at `g` (`T0SeedS2R`)
- 🟡 [s3-weak](s3-weak/README.md) — S3 when the drop at `r` is weak, or the drop-side absorption fails at `p` (`T0SeedS3R`)

Depends on (not a child): [drop-keeps-inv](../../drop-keeps-inv/README.md) (`HDropInputsV3`: the field `ws` in `hSeeds_of_R`, also the field `ab` in `hSeeds_of_R2`)

## Points

- Notation here: `T = M.take x` with valuation `τ`; `W_M(i)`, `W_T(i)`, `W_N(i)` are the bump terms `bumpW` of the column `i` in `M`, `T`, `N`; `G0`, `G0′` are the sums of `o_M(k)`, `o_T(k)` over the children `k < x` of `r`; `omid = ψ_{v(r)}(Y0)` when `o_M(r) = ψ_{v(r)}(Y0 + 1)`.
- Fields and the places that use them. S1 (full node): the engines `t0_otdG2` (`WfDrL4.lean`), `V3T0OTDAbsU.lean`, `V3T0OTDAbsU0.lean`. S1 (only `◁`), S2, S3: the engine `t0_dep_lhdU` through `t0_coreG2` and `V3T0CoreAbsU.lean`. The upper bounds of the lower-bound side: S1 in `hCntAtG0_of` (`V3LBT0Main.lean`), S2 in `hT0BaseB_of`, S3 in `hT0BaseP_of` (`V3LBT0B.lean`, only `<`).
- The present form was measured field by field on all 86 sets by `tmp/codex/inv3v3_inputs_audit_20261101.py` (exact `◁`, `n = 2, 3`): S1 7,814,666 instances, S2 530,410, S3 348,832, 0 failures.
- How S2 and S3 are proved outside the exceptional cases (`V3AT0S23.lean`, `V3AT0S2W.lean`, `V3AT0SeedMono.lean`):
  - S2 follows from the sum-level fact `ω^{G0} + ω^{G0′} ◁ ω^{G0+1}` and the absorption `AbsAt M N g` (`t0_S2_sum2`, a copy of `t0_S2_of_sum` with the absorption at the one column `g` and with `PV2`). S3 follows from `omid + o_T(r) ◁ o_M(r)` and `AbsAt M N p` (`t0_S3_sum2`).
  - The sum-level fact of S2 holds when no child of `r` changes weakly: the drop input `ws` gives the strong relation `BRelS G0′ (G0 + 1)` (`g_levelB2`), and `s2Sum_of_brel` turns it into the fact. The sum-level fact of S3 holds when the drop at `r` is strong (`lhd_sum_of_lhd`).
  - `AbsAt M N i` at a seed column follows from the drop-side absorption `AbsDropAt` (the summands `q` of `v(P_1 i)` with `W_T(i) ≤ q < W_M(i)` satisfy `q ◁ W_M(i)`) and `W_T(i) ≤ W_N(i)`. At the seed columns `W_T(i) ≤ W_N(i)` is proved outright (`t0_mono_seedG`, `t0_mono_seedP`): the values under the bump children of a seed column do not pass through a column that depends on `x`.
- The context of an arbitrary valuation of `N` is `T0NCtx`, built from the drop conclusion alone (`t0NCtx2`). The explicit forms computed for the lower bounds (`t0_og_forms`, `t0_base_B`, `t0_base_P`) assume `Good3` of `N`, an output of the step that takes `hSeeds`; they cannot be used here.
- False form: the drop-side absorption at the seed column of S3 (`AbsDropAt M x ρ τ p` for every S3 configuration). It fails on the standard 38-column matrix `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,1)(11,2,0)(9,2,1)(10,2,1)(11,1,0)(12,2,1)(11,1,0)(12,0,0)(13,1,1)(14,1,1)(10,2,0)(11,3,1)(12,3,1)(13,1,0)(14,2,1)(14,0,0)` at `p = 33` (measured with exact `◁`, `resid.py`; S3 itself holds there, because the summand is below `W_N(p)`). For this reason the residuals keep `AbsAt M N` where the drop side fails.
- False forms of the older lemmas: `t0_S2G` (`V3T0G.lean`) and `t0_S3` (`V3T0S3.lean`) assume the strong absorption `AbsWN` at every column before `r` (false on a standard 39-column matrix, `V3T0AbsFalse.lean`), `ω^{G0′} ⊴ ω^{G0}` (false in 1,566 of 139,963 S2 configurations of the measurement below) and `o_T(r) ◁ o_M(r)` (false in 914 of 90,801 S3 configurations).
- Measurement of the pieces (`resid.py`, exact `◁`, all matrices of the 79 sets below 100 MB, 5,142,121 matrices, 1,521,708 steps; log `resid_v2.log`, sum by `resid_sum.py`):
  - S2: 139,963 configurations; the sum-level fact holds in all; a child of `r` changes weakly in 9,388, and then it is `x − 1` alone.
  - S3: 90,801 configurations; the drop at `r` is weak in 914, always with `r = x − 1` and `o_T(r) = ψ_{w′}(0)`; the sum-level fact holds in all 914.
  - Drop-side window (a summand in `[W_T, W_M)`) at the seed column: S2 202 configurations, all with `q ◁ W_M`; S3 31 configurations, 30 with `q ◁ W_M` and the one failure above.
  - Window of `AbsAt` (a summand in `[W_N, W_M)`, `n = 2, 3`) at the seed column: S2 90 instances, S3 1 instance, all with `q ◁ W_M`. Smallest S2 example: `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(1,1,1)(2,1,1)(2,1,1)(2,1,0)(3,2,1)(4,2,1)(5,0,0)`, `n = 2`, `g = 8`.
- Classification of S1 (`cls.py`, 8 sets, at most 6,000 matrices each; log `cls_cap6000.log`): strong 21,858 instances, weak with `v(r) ≤ v(g)` 222, weak with `v(r) > v(g)` 956; the drop at `r` is weak in 589 of 14,258 steps, with `r = x − 1` in 111 and a bump-type `r` above `x − 1` in 478.
- Graft tests (`graft1.py`, `graft2.py`): the two known matrices where `AbsWN` fails at `t = 0`, and the 32-column counterexample to `HUAC` (`V3HUACFalse.lean`), cut at every column and closed by a column `(a,0,0)`: no failure of S1, S2, S3.
- The Lean files `V3AT0S1.lean`, `V3AT0S23.lean`, `V3AT0SeedMono.lean` are generated by `gen_s1.py`, `gen_s23.py`, `gen_mono.py` from line ranges of existing files (copies with `PV2`/`WCS2` and with the absorption at one column). If the source files change, check the ranges and generate again.
- Both `t = 0` hypotheses together (`hT0_of_R2`, `V3AT0AbsFin.lean`; `hT0_of_R3`, `V3AT0AbsDep.lean`): from `HDropInputsV3` and three residuals, `T0SeedS2R2`, `T0SeedS3R2` and the absorption residual `T0AbsWeakRes2` (or its narrower form `T0AbsWeakRes3`, see `../t0-absorb`), one gets `hSeeds` and `hAbsU`. `hAbsU` is proved from `hSeeds` there (`hAbsU_of_seeds_weak`), so the seed facts are used twice: as the hypothesis `hSeeds` of the top theorem and inside the proof of `hAbsU`.
- The narrowest assembly (`hT0_of_comp`, `V3AT0S3Comp.lean`): `hSeeds` and `hAbsU` from `HDropInputsV3` and five residuals, `T0S2CompW`, `T0SeedAbsGW`, `T0S3CompW`, `T0SeedAbsPW` (the children here) and `T0AbsWeakRes4` (`../t0-absorb/abs-weak`). Three of them speak of `M` and `M.take x` only (`T0S2CompW`, `T0S3CompW`, and the first alternative of `T0AbsWeakRes4`).
- Check of the forms for the assembly (`draft_check_forms.lean`, green, not part of the build): `translation_order_res30 hDI hF (hT0_of_R2 hDI h2 h3 hw).2 (hT0_of_R2 hDI h2 h3 hw).1 …` type-checks, with `h2 : T0AtV3 T0SeedS2R2`, `h3 : T0AtV3 T0SeedS3R2`, `hw : T0AtV3 T0AbsWeakRes2`; the same with `hT0_of_R3` (`hw : T0AtV3 T0AbsWeakRes3`) and with `hT0_of_comp hDI h2c h2a h3c h3a hw` (the five residuals). These statements can replace the two hypotheses `hAbsU`, `hSeeds` of the top theorems.
- Big sets (`resid.py` under the lock, all matrices; log `resid_big.log`, sum by `resid_sum.py`): in the seven sets above 100 MB, `graftQ3`, `graftA3`, `t2ext`, `ext2`, `ext2n2`, `expPt2`, `std_b` (14,545,072 matrices, 3,877,380 steps of type `t = 0`) there are 125,242 S2 configurations and 83,615 S3 configurations; no child of `r` changes weakly, the drop at `r` is always strong; the drop-side window is nonempty at `g` in 280 configurations and at `p` in 9, always with `q ◁ W_M`; the window of `AbsAt` is nonempty at `g` in 138 instances and at `p` in 2, all with `q ◁ W_M`. So the exceptional cases of the residuals do not occur in the seven big sets.
