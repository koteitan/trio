[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t0-seeds

the values around `g = P_0(r)` drop by `◁` in `M[n]` (`T0SeedsN`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

At a step of type `t = 0`, for every `n ≥ 2`, every valuation `σ` of `N = M[n]` and `g = P_0(r)`:

- S1: if `r` is a counted child of `g`, then `o_M(g) = ψ_{v(g)}(X)`, `o_N(g) = ψ_{v(g)}(X′)`, `o_N(g)` is in standard form, `o_N(g) ◁ o_M(g)`, and `RClaimU U ρ σ g` for every set of levels `U`,
- S2: if `r` is the bump child of `g` (rows 1 and 2 of `g` are nonzero), then `v_N(g) ◁ v_M(g)`,
- S3: if `g` is the bump child of `p = P_0(g)` (rows 1 and 2 of `p` are nonzero), then `v_N(p) ◁ v_M(p)`.

The hypothesis `hSeeds` of `translation_order_res30`, in exactly its form, is proved from the children:
`hSeeds_of_S2_S3` (from the two fields S2 and S3) and `hSeeds_of_sums` (from the four residuals of the open children).

Lean: `T0SeedsN` (`V3T0Bad.lean`), `RClaimU` (`V3RelRU.lean`), `T0SeedS2`, `T0SeedS3`, `hSeeds_of_S2_S3` (`V3AT0Seeds.lean`), `hSeeds_of_sums` (`V3AT0S23.lean`)

## Tree

- ✅ [s1-node](s1-node/README.md) — S1: `o(g)` drops as a node with `RClaimU` when `r` is a counted child of `g` (`t0_S1_step`)
- 🚨 [s2-sum](s2-sum/README.md) — S2: the sum-level fact `ω^{G0} + ω^{G0′} ◁ ω^{G0+1}` at the bump child `r` (`T0S2Sum`)
- 🚨 [s3-sum](s3-sum/README.md) — S3: the sum-level fact `omid + o_T(r) ◁ o_M(r)` when the drop at `r` is weak (`T0S3Sum`)
- 🚨 [seed-abs](seed-abs/README.md) — the absorption `AbsAt` at the seed columns `g` (S2) and `p` (S3) (`T0SeedAbsG`, `T0SeedAbsP`)

## Points

- Fields and the places that use them. S1 (full node: forms, standard form, `◁`, `RClaimU`): the engines `t0_otdG2` (`WfDrL4.lean`), `V3T0OTDAbsU.lean`, `V3T0OTDAbsU0.lean`. S1 (only `◁`), S2, S3: the engine `t0_dep_lhdU` through `t0_coreG2` and `V3T0CoreAbsU.lean`. The upper bounds of the lower-bound side: S1 in `hCntAtG0_of` (`V3LBT0Main.lean`), S2 in `hT0BaseB_of`, S3 in `hT0BaseP_of` (`V3LBT0B.lean`, only `<`).
- The present form was measured field by field on all 86 sets by `tmp/codex/inv3v3_inputs_audit_20261101.py` (exact `◁`, `n = 2, 3`): S1 7,814,666 instances, S2 530,410, S3 348,832, 0 failures; `RClaimU` certified in every instance by a sufficient condition.
- Classification for the proof (`probes/cls.py`, 8 sets, at most 6,000 matrices each, 14,258 steps, `n = 2, 3`, exact `◁`; log `probes/cls_cap6000.log`). `T` = `M.take x`.
  - The drop at `r` is strong (`o_T(r) ◁ o_M(r)`) in 13,669 steps and weak in 589. In every weak step `o_T(r) = ψ_{w′}(0)` with `w′ < v(r)`; `r = x − 1` in 111 of them and `r ≠ x − 1` (a bump-type `r` above `x − 1`) in 478.
  - S1: strong 21,858 instances, weak with `v(r) ≤ v(g)` 222, weak with `v(r) > v(g)` 956. The first copy root is not counted at `g` in `N` in 326 instances, all strong.
  - S2: 2,240 instances, all with a strong drop at `r`. The old hypothesis `ω^{G0′} ⊴ ω^{G0}` of `t0_S2G` fails in 512 of them; the sum-level fact holds in all.
  - S3: strong 1,396, weak 180; the sum-level fact holds in all.
  - No window of `AbsAt` (a summand `q` of `v(P_1 i)` with `ω² ≤ q`, `W_N(i) ≤ q < W_M(i)`) occurs in this sample at any column.
- The explicit forms computed for the lower bounds (`t0_og_forms`, `t0_base_B`, `t0_base_P`) assume `Good3` of `N`, which is an output of the step that takes `hSeeds` as input. They cannot be used here. The proofs use the context `T0NCtx` of an arbitrary valuation of `N`, built from the drop conclusion alone (`t0NCtx2`, `V3AT0S1.lean`).
- The older lemmas `t0_S2G` (`V3T0G.lean`) and `t0_S3` (`V3T0S3.lean`) assume the strong absorption `AbsWN` at every column before `r` (false on a standard 39-column matrix, `V3T0AbsFalse.lean`) and the strong forms `ω^{G0′} ⊴ ω^{G0}`, `o_T(r) ◁ o_M(r)` (false in 512 and 180 instances of the sample above). The proofs here use `t0_S2GW`, `t0_S3W` (`V3T0BadS2.lean`, `V3T0BadS3.lean`), copied with the absorption only at the one column where it is used.
- Graft tests (`probes/graft1.py`, `probes/graft2.py`): the two known matrices where `AbsWN` fails at `t = 0`, and the 32-column counterexample to `HUAC`, cut at every column and closed by a column `(a,0,0)`: no failure of S1, S2, S3 and no window at a seed column.
