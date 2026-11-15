[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# s2-weak

S2 when a child of `r` changes weakly in `M.take x`, or the drop-side absorption fails at `g` (`T0SeedS2R`)

Status: 🚨 open

## Lemma

At a step of type `t = 0`, let `r` be the bump child of `g = P_0(r)` (rows 1 and 2 of `g` are nonzero), `τ` a valuation of `T = M.take x`, `n ≥ 2`, `σ` a valuation of `N = M[n]`. Assume one of:

- some child `k < x` of `r` has `o_τ(k) ≠ o_M(k)` and not `v_τ(k) ⊴ v_M(k)` (a weak change),
- the drop-side absorption fails at `g`: some summand `q` of `v(P_1 g)` with `W_T(g) ≤ q < W_M(g)` does not satisfy `q ◁ W_M(g)`.

Then `v_N(g) ◁ v_M(g)`.

Outside these two cases S2 is proved (`t0SeedS2_of_R`, from the drop input `ws`).

Lean: `T0SeedS2R`, `t0SeedS2_of_R`, `hSeeds_of_R` (`V3AT0SeedMono.lean`); `T0SeedS2R2`, `t0SeedS2R_of_R2`, `hSeeds_of_R2` (`V3AT0SeedR2.lean`); finer residuals `T0S2SumW` (`V3AT0S2W.lean`), `T0SeedAbsGW` (`V3AT0SeedMono.lean`), `hSeeds_of_weak`

## Tree

No children. This lemma is a leaf.

## Points

- The statement is the field S2 of `T0SeedsN` restricted to two cases. S2 itself was measured with 0 failures on all 86 sets (530,410 instances, `tmp/codex/inv3v3_inputs_audit_20261101.py`).
- How often the cases occur (`../resid.py`, the 79 sets below 100 MB, 139,963 S2 configurations): a weakly changed child in 9,388 configurations, always the single child `x − 1`; a failing drop-side absorption at `g` in none (the drop-side window is nonempty in 202 configurations, always with `q ◁ W_M(g)`).
- The same statement with the known facts as premises (`T0SeedS2R2`, proved sufficient by `t0SeedS2R_of_R2` from the drop conclusion and the drop input `ab`): in the first case the weak child `k` has `WkVA (v_τ(k)) (v_M(k))`, `WCSP2 M ρ k (v_τ(k))` and `CntX M ρ k`; in the second case `WkVA (v_τ(g)) (v_M(g))`, `WCSP2 M ρ g (v_τ(g))`, and `g` has no counted child in `M`.
- A finer route, proved in Lean (`hSeeds_of_weak`): S2 follows from two narrower statements.
  - `T0S2SumW`: with a weakly changed child of `r`, still `ω^{G0} + ω^{G0′} ◁ ω^{G0+1}`. Measured: holds in all 9,388 configurations. It speaks of `M` and `T` only.
  - `T0SeedAbsGW`: where the drop-side absorption fails at `g`, still `AbsAt M N g`. No instance in the measured sets.
- The weak change at `x − 1` is the lost upgrade: `x − 1` upgrades to an ancestor in `M` and has no upgrade in `T`, and its parent `r` is the bump child of `g`. This is the grafted bad shape `Bad2` (`V3InvW.lean`) with `r ≠ x − 1`.
- Routes that failed for the same statement on `Bad2` matrices, in the earlier chain of residuals (`V3T0BadS2.lean`, the notes at the top of `V3TopT2B.lean`): the sum-level fact was derived from a component fact of `ω^{G0′}` (`T0BadSeedsH6`, `lhd_sum_dom`), and that from `HUAC` (the components of `v(P_1 n)` are bounded by those of `v(n)` when `n` upgrades to an ancestor). `HUAC` is false on a standard 32-column matrix (`V3HUACFalse.lean`), and its restriction to steps `B2Step` is false on a standard 28-column `Bad2` matrix (`WfB2SFalse.lean`).
- The old hypothesis `ω^{G0′} ⊴ ω^{G0}` of `t0_S2G` is false in 1,566 of the 139,963 configurations. Do not use it.
- Material: `g_levelB2` (`WfSdP2.lean`) gives the weak child from the drop input `ws`; `lhd_sum_dom` (`V3T0BadS2.lean`) gives the sum-level fact from a domination of the components of `ω^{G0′}` by `0`, `G0`, the components of `G0` and of the subscript.
