[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# s2-weak

S2 when a child of `r` changes weakly in `M.take x`, or the drop-side absorption fails at `g` (`T0SeedS2R`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

At a step of type `t = 0`, let `r` be the bump child of `g = P_0(r)` (rows 1 and 2 of `g` are nonzero), `τ` a valuation of `T = M.take x`, `n ≥ 2`, `σ` a valuation of `N = M[n]`. Assume one of:

- some child `k < x` of `r` has `o_τ(k) ≠ o_M(k)` and not `v_τ(k) ⊴ v_M(k)` (a weak change),
- the drop-side absorption fails at `g`: some summand `q` of `v(P_1 g)` with `W_T(g) ≤ q < W_M(g)` does not satisfy `q ◁ W_M(g)`.

Then `v_N(g) ◁ v_M(g)`.

Outside these two cases S2 is proved (`t0SeedS2_of_R`, from the drop input `ws`).

It is enough to prove two narrower statements, the children (`t0SeedS2_of_comp` gives S2 at a step from them and `HDropInputsV3`; `hSeeds_of_comp`):

- `T0S2CompW` (first case): at the weakly changed child `k`, every component of `v_τ(k)` at a level `u ≤ v_τ(k)` is `0` or at most a component of `v_M(k)`,
- `T0SeedAbsGW` (second case): where the drop-side absorption fails at `g`, still `AbsAt M N g`.

Lean: `T0SeedS2R`, `t0SeedS2_of_R`, `hSeeds_of_R` (`V3AT0SeedMono.lean`); `T0SeedS2R2`, `t0SeedS2R_of_R2`, `hSeeds_of_R2` (`V3AT0SeedR2.lean`); finer residuals `T0S2SumW` (`V3AT0S2W.lean`), `T0SeedAbsGW` (`V3AT0SeedMono.lean`), `hSeeds_of_weak`; `T0S2CompW`, `t0S2SumW_of_comp`, `lhd_sum_omega_weak`, `comps_omega_le`, `hSeeds_of_comp` (`V3AT0S2Comp.lean`), `t0SeedS2_of_comp` (`V3AT0SeedComp.lean`)

## Tree

- 🚨 [s2-comp](s2-comp/README.md) — the components of `v_τ(k)` at a weakly changed child `k` of `r` are `0` or at most components of `v_M(k)` (`T0S2CompW`)
- 🚨 [s2-seed-abs](s2-seed-abs/README.md) — where the drop-side absorption fails at `g` (with `r` its bump child), still `AbsAt M M[n] g` (`T0SeedAbsGW`)

Depends on (not a child): [drop-keeps-inv](../../../drop-keeps-inv/README.md) (`HDropInputsV3`: the field `ws`, in `t0SeedS2_of_comp`)

## Points

- The statement is the field S2 of `T0SeedsN` restricted to two cases. S2 itself was measured with 0 failures on all 86 sets (530,410 instances, `tmp/codex/inv3v3_inputs_audit_20261101.py`).
- How often the cases occur (`../resid.py`, the 79 sets below 100 MB, 139,963 S2 configurations): a weakly changed child in 9,388 configurations, always the single child `x − 1`; a failing drop-side absorption at `g` in none (the drop-side window is nonempty in 202 configurations, always with `q ◁ W_M(g)`).
- The same statement with the known facts as premises (`T0SeedS2R2`, proved sufficient by `t0SeedS2R_of_R2` from the drop conclusion and the drop input `ab`): in the first case the weak child `k` has `WkVA (v_τ(k)) (v_M(k))`, `WCSP2 M ρ k (v_τ(k))` and `CntX M ρ k`; in the second case `WkVA (v_τ(g)) (v_M(g))`, `WCSP2 M ρ g (v_τ(g))`, and `g` has no counted child in `M`.
- A finer route, proved in Lean (`hSeeds_of_weak`): S2 follows from two narrower statements.
  - `T0S2SumW`: with a weakly changed child of `r`, still `ω^{G0} + ω^{G0′} ◁ ω^{G0+1}`. Measured: holds in all 9,388 configurations. It speaks of `M` and `T` only. It is now derived from the component form `T0S2CompW` (next point).
  - `T0SeedAbsGW`: where the drop-side absorption fails at `g`, still `AbsAt M N g`. No instance in the measured sets.
- The sum-level fact follows from the component form, proved in Lean (`t0S2SumW_of_comp`, `V3AT0S2Comp.lean`). At a weakly changed child `k` of `r`:
  - `k` is the last child of `r` in `T`, and the earlier children keep their `o` (`o_same_before_e2`, because row 2 of `r` is nonzero),
  - `v(k)` changes, so `k` has no counted child in `T` and in `M` (`chg_struct`): `o_τ(k) = ψ_{w′}(0)` and `o_M(k) = ψ_v(0)` with `w′ = v_τ(k) < v = v_M(k)`, `1 ≤ w′`,
  - so `G0 = A + ψ_v(0)` and `G0′ = A + ψ_{w′}(0)`, where `A` is the sum of the `o` of the earlier children,
  - term lemma `lhd_sum_omega_weak`: if every component of `w′` at a level `u ≤ w′` is `0` or at most a component of `v`, then `ω^{A + ψ_v(0)} + ω^{A + ψ_{w′}(0)} ◁ ω^{A + ψ_v(0) + 1}`. It applies `lhd_sum_dom` with two facts about the components of `ω^X`: from above, a component of `ω^X = ψ_s(Y)` is `Y` or a component of `X` (`comps_omega_le`, new); from below, the components of `X` are dominated by those of `ω^X` and `0` (`dom_comps_omega`, `V3OmegaComps.lean`).
- Measured (`s2_target.py`, all matrices of the 79 sets below 100 MB, 5,142,121 matrices, 139,963 S2 configurations, 9,388 with a weakly changed child; log `s2_target_full.log`). In all 9,388:
  - the weak child is `x − 1` alone, `o_τ(k)` is the leaf `ψ_{w′}(0)`,
  - `x − 1` upgrades in `M` to an ancestor `t` above `g` (never to `r`, never to `g`), and `v_M(k) = v_M(t)`,
  - the component form `T0S2CompW` holds; also the form with `v_M(r)` in place of `v_M(k)`, the hypothesis of `lhd_sum_dom`, and the sum-level fact,
  - `r` has no earlier child in 1,566 configurations and some in 7,822 (the 1,566 are the configurations where the old strong form `ω^{G0′} ⊴ ω^{G0}` fails). Smallest example (20 columns, `k = 18`, `t = 12`, `r = 17`, `g = 16`): `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(4,2,0)(5,3,1)(6,3,1)(7,2,0)(7,0,0)`, `w′ = ω + 1`, `v_M(k) = Ω_ω`, `v_M(r) = Ω_ω + ω`.
- Graft test of the component forms (`../s3-weak/graft_comp.py`, log `../s3-weak/graft_comp.log`): every prefix of three bases, the 28-column `Bad2` matrix where `B2Step` fails (`WfB2SFalse.lean`), the 32-column counterexample to `HUAC`, the 39-column matrix where `AbsWN` fails, closed by a column `(a,0,0)`, also with one extra column before it. 2,447 standard matrices, 245 S2 configurations (2 with a weakly changed child), 225 S3 configurations (2 with a weak drop at `r`). In these four the component forms `T0S2CompW`, `T0S3CompW` hold, and so do the sum-level facts and S2, S3. Two of them come from the 28-column base: `…(5,3,0)(6,4,1)(7,4,1)(8,3,0)(8,0,0)` (S2) and `…(8,3,0)(9,0,0)` (S3), with `k = 26`, upgrade target `t = 19`, `v(P_1 k) = ω + 1`, `v_M(k) = v_M(t) = ψ_{ω+1}(1)`, `v_τ(k) = ω + 2`; the absorbed summand `ω` is not `◁` the bump term `ψ_{ω+1}(1)`, and its component `1` appears again in the subscript `ω + 1` of that bump term.
- False form of a sufficient condition: "`G0′ < G0` and every component of `G0′` is at most `G0` or a component of `G0`" does not give the sum-level fact. With `G0 = Ω_1`, `G0′ = 5`: `ω^{G0} = Ω_1`, `ω^{G0′} = ω^5`, `ω^{G0+1} = ψ_1(1)`, and `Ω_1 + ω^5 ◁ ψ_1(1)` is false (exact `◁`; the component `5` is not dominated in `Ω_1·2`). The dominators allowed by `lhd_sum_dom` are `0`, the argument `b` of `ω^{G0} = ψ_s(b)`, the components of `b` and of `s`; `G0` itself is not among them.
- What the drop inputs give is weaker than the component form: `WCSP2 M ρ k (v_τ(k))` bounds a component of `w′` by `ψ_{w′}(0)` or by a component of `v_M(r)`. The first alternative does not help: when `r` has no earlier child, `ω^{G0} = ψ_v(0)` has the argument `0`, and the only dominators in `lhd_sum_dom` are `0` and the components of `v`.
- The weak change at `x − 1` is the lost upgrade: `x − 1` upgrades to an ancestor in `M` and has no upgrade in `T`, and its parent `r` is the bump child of `g`. This is the grafted bad shape `Bad2` (`V3InvW.lean`) with `r ≠ x − 1`.
- Routes that failed for the same statement on `Bad2` matrices, in the earlier chain of residuals (`V3T0BadS2.lean`, the notes at the top of `V3TopT2B.lean`): the sum-level fact was derived from a component fact of `ω^{G0′}` (`T0BadSeedsH6`, `lhd_sum_dom`), and that from `HUAC` (the components of `v(P_1 n)` are bounded by those of `v(n)` when `n` upgrades to an ancestor). `HUAC` is false on a standard 32-column matrix (`V3HUACFalse.lean`), and its restriction to steps `B2Step` is false on a standard 28-column `Bad2` matrix (`WfB2SFalse.lean`).
- The old hypothesis `ω^{G0′} ⊴ ω^{G0}` of `t0_S2G` is false in 1,566 of the 139,963 configurations. Do not use it.
- Material: `g_levelB2` (`WfSdP2.lean`) gives the weak child from the drop input `ws`; `lhd_sum_dom` (`V3T0BadS2.lean`) gives the sum-level fact from a domination of the components of `ω^{G0′}` by `0`, `G0`, the components of `G0` and of the subscript.
