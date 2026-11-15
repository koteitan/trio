[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# s3-weak

S3 when the drop at `r` is weak, or the drop-side absorption fails at `p` (`T0SeedS3R`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

At a step of type `t = 0`, let `g = P_0(r)` be the bump child of `p = P_0(g)` (rows 1 and 2 of `p` are nonzero), `τ` a valuation of `T = M.take x`, `n ≥ 2`, `σ` a valuation of `N = M[n]`. Assume one of:

- the drop at `r` is weak: not `o_τ(r) ◁ o_M(r)`,
- the drop-side absorption fails at `p`: some summand `q` of `v(P_1 p)` with `W_T(p) ≤ q < W_M(p)` does not satisfy `q ◁ W_M(p)`.

Then `v_N(p) ◁ v_M(p)`.

Outside these two cases S3 is proved (`t0SeedS3_of_R`).

It is enough to prove two narrower statements, the children (`t0SeedS3_of_comp` gives S3 at a step from them; `hSeeds_of_comp`, `hT0_of_comp`):

- `T0S3CompW` (first case): every component of `v_τ(r)` at a level `u ≤ v_τ(r)` is `0` or at most a component of `v_M(r)`,
- `T0SeedAbsPW` (second case): where the drop-side absorption fails at `p`, still `AbsAt M N p`.

Lean: `T0SeedS3R`, `t0SeedS3_of_R`, `hSeeds_of_R` (`V3AT0SeedMono.lean`); `T0SeedS3R2`, `t0SeedS3R_of_R2`, `hSeeds_of_R2` (`V3AT0SeedR2.lean`); finer residuals `T0S3Sum` (`V3AT0S23.lean`), `T0SeedAbsPW` (`V3AT0SeedMono.lean`), `hSeeds_of_weak`; `T0S3CompW`, `t0S3Sum_of_comp`, `hT0_of_comp` (`V3AT0S3Comp.lean`), `t0SeedS3_of_comp` (`V3AT0SeedComp.lean`)

## Tree

- 🚨 [s3-comp](s3-comp/README.md) — at a weak drop at `r`, the components of `v_τ(r)` are `0` or at most components of `v_M(r)` (`T0S3CompW`)
- 🚨 [s3-seed-abs](s3-seed-abs/README.md) — where the drop-side absorption fails at `p` (with `g` its bump child), still `AbsAt M M[n] p` (`T0SeedAbsPW`)

## Points

- The statement is the field S3 of `T0SeedsN` restricted to two cases. S3 itself was measured with 0 failures on all 86 sets (348,832 instances, `tmp/codex/inv3v3_inputs_audit_20261101.py`).
- How often the cases occur (`../resid.py`, the 79 sets below 100 MB, 90,801 S3 configurations): a weak drop at `r` in 914 configurations, always with `r = x − 1` and `o_τ(r) = ψ_{w′}(0)`; a failing drop-side absorption at `p` in 1 configuration (the 38-column matrix in the parent README), where the summand is below `W_N(p)` for `n = 2, 3`, so the window of `AbsAt M N p` is empty.
- The same statement with the known facts as premises (`T0SeedS3R2`, proved sufficient by `t0SeedS3R_of_R2` from the drop conclusion and the drop input `ab`): in the first case `o_τ(r)` is a weak leaf `ψ_{w′}(0)` with `WkVA w′ (v_M(r))`, `WCS2 (v_M(g)) w′` and `CntX M ρ r` (`po_lhd_or_weak2`); in the second case `WkVA (v_τ(p)) (v_M(p))`, `WCSP2 M ρ p (v_τ(p))`, and `p` has no counted child in `M`.
- A finer route, proved in Lean (`hSeeds_of_weak`): S3 follows from two narrower statements.
  - `T0S3Sum`: with a weak drop at `r`, still `omid + o_τ(r) ◁ o_M(r)`. Measured: holds in all 914 configurations. It speaks of `M` and `T` only.
  - `T0SeedAbsPW`: where the drop-side absorption fails at `p`, still `AbsAt M N p`. Measured: 1 configuration, holds for `n = 2, 3`.
- In all 914 weak configurations the component form holds as well: every component of `w′ = v_τ(r)` at a level `u ≤ w′` is `0` or at most a component of `v_M(r)`. This is the residual `T0S3CompW`, and it gives `T0S3Sum`, proved in Lean (`t0S3Sum_of_comp`, `V3AT0S3Comp.lean`): the drop conclusion gives the weak leaf `o_τ(r) = ψ_{w′}(0)` with `w′ = v_τ(r) < v_M(r)` (`po_lhd_or_weak2`), `o_M(r) = ψ_v(Y0 + 1)` and `omid = ψ_v(Y0)` (`o_r_omid`), and `lhd_sum_weak` (`V3T0BadS3.lean`) concludes.
- Graft test of the component forms (`graft_comp.py`, log `graft_comp.log`): every prefix of three bases, the 28-column `Bad2` matrix where `B2Step` fails (`WfB2SFalse.lean`), the 32-column counterexample to `HUAC`, the 39-column matrix where `AbsWN` fails, closed by a column `(a,0,0)`, also with one extra column before it. 2,447 standard matrices, 245 S2 configurations (2 with a weakly changed child), 225 S3 configurations (2 with a weak drop at `r`). In these four the component forms `T0S2CompW`, `T0S3CompW` hold, and so do the sum-level facts and S2, S3. Two of them come from the 28-column base: `…(5,3,0)(6,4,1)(7,4,1)(8,3,0)(8,0,0)` (S2) and `…(8,3,0)(9,0,0)` (S3), with `k = 26`, upgrade target `t = 19`, `v(P_1 k) = ω + 1`, `v_M(k) = v_M(t) = ψ_{ω+1}(1)`, `v_τ(k) = ω + 2`; the absorbed summand `ω` is not `◁` the bump term `ψ_{ω+1}(1)`, and its component `1` appears again in the subscript `ω + 1` of that bump term.
- The two component forms `T0S2CompW` ([s2-weak](../s2-weak/README.md)) and `T0S3CompW` are the same statement at the column that lost its upgrade (`k = x − 1`, a child of `r` in S2 and `r` itself in S3): the components of `v_τ(k)` are `0` or at most components of `v_M(k)`. Both speak of `M` and `T` only.
- The weak drop at `r = x − 1` is the lost upgrade: `x − 1` upgrades to an ancestor `k` in `M` and has no upgrade in `T`, so `v_τ(r) = v(P_1 r) + 1` and `v_M(r) = v(P_1 r) + (the last summand of v(k))`. The weak case of the drop conclusion carries `UpgBad` (`CntX`, `V3DropMain.lean`): the strong absorption at the upgrade fails, that is, some summand of `v(P_1 r)` below that last summand is absorbed in `v_M(r)` without being `◁` it. The parent `g` of `r` is the bump child of `p`: this is the grafted bad shape `Bad2` (`V3InvW.lean`) with `r = x − 1`.
- Routes that failed for the same statement on `Bad2` matrices, in the earlier chain of residuals (`V3T0BadS3.lean`, the notes at the top of `V3TopT2B.lean`): the component form was derived from `HUAC` (the components of `v(P_1 n)` are bounded by those of `v(n)` when `n` upgrades to an ancestor). `HUAC` is false on a standard 32-column matrix (`V3HUACFalse.lean`); its restriction to steps `B2Step` is false on a standard 28-column `Bad2` matrix (`WfB2SFalse.lean`). In the 32-column matrix the failing column is not in an S3 configuration (`../graft2.py`: its row-0 parent is not a bump child).
- What the weak configurations look like (`show_weak.py` on `lift1` and `graftB`, 146 and 36 configurations; logs `show_weak_lift1.log`, `show_weak_graftB.log`): the upgrade target of `r = x − 1` is never `g`; one to three summands of `V = v(P_1 r)` are absorbed in `v_M(r) = V + W`, and in every configuration some absorbed summand `q` is not `◁ W`. Typical values: `V = ω`, `W = ψ_ω(…)`, `v_M(r) = W`, `v_τ(r) = ω + 1`. The component form holds there because the components of `V` appear again in the subscript of `W`. In the counterexample to `HUAC` the absorbing term is `Ω_{ω+ω}`, whose subscript does not contain the absorbed component `ω²`.
- Graft test (`graft3.py`, log `graft3.log`): S3 configurations built on every prefix of the 32-column counterexample to `HUAC` and of the 39-column matrix where `AbsWN` fails, by appending `bump(p)`, a column `(e0 + 1, b, 0)` or `(e0 + 1, b, 1)`, optionally one more column, and `(a, 0, 0)`: of 4,095 candidates 50 are standard, 16 are S3 configurations, 1 has a weak drop at `r`; S3 holds in all 16.
- The drop inputs do not give the component form: the field `ua` of `HDropInputsV3` has the alternative `WCSP2`, which bounds the components of `v_τ(r)` only by `ψ_{w′}(0)` or by components of `v(g)`, not of `v_M(r)`.
