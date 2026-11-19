[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# s2-seed-abs

where the drop-side absorption fails at `g` (with `r` its bump child), still `AbsAt M M[n] g` (`T0SeedAbsGW`)

Status: 🚨 open

## Lemma

At a step of type `t = 0`, let `r` be the bump child of `g = P_0(r)` (rows 1 and 2 of `g` are nonzero), `τ` a valuation of `T = M.take x`, `n ≥ 2`, `σ` a valuation of `N = M[n]`. If the drop-side absorption fails at `g` (some summand `q` of `v(P_1 g)` with `W_T(g) ≤ q < W_M(g)` does not satisfy `q ◁ W_M(g)`), then `AbsAt M N g`: every summand `q` of `v(P_1 g)` with `ω² ≤ q` and `W_N(g) ≤ q < W_M(g)` satisfies `q ◁ W_M(g)`.

Lean: `T0SeedAbsGW`, `t0SeedAbsG_of_W`, `t0_mono_seedG` (`V3AT0SeedMono.lean`), `AbsDropAt`, `absAt_of_drop_mono` (`V3AT0Abs.lean`), `t0SeedS2_of_comp` (`V3AT0SeedComp.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- No instance of the premise on the generated sets either (2026-11-20; `agents/std-has-inv/t01_std_b.log`, `t01_std_low10.log`, `resid`): of the 31,273 S2 configurations of `std_b` the drop-side window is nonempty in 60, and in 2 of the 3,750 of the standard matrices above `(0,0,0)(1,1,1)` up to length 10, always with `q ◁ W_M(g)`. The window of the conclusion is nonempty in 7 on `std_b`, always with `q ◁ W_M(g)`.
- Where the drop-side absorption holds at `g`, `AbsAt M N g` is proved: `W_T(g) ≤ W_N(g)` (`t0_mono_seedG`), so the window of `AbsAt` lies inside the drop-side window (`absAt_of_drop_mono`). Only the failing case is left.
- No instance of the premise in the measurements (`../../resid.py`, exact `◁`): on all matrices of the 79 sets below 100 MB (139,963 S2 configurations) the drop-side window at `g` is nonempty in 202 configurations, always with `q ◁ W_M(g)`; in the seven big sets (125,242 S2 configurations, `../../resid_big.log`) it is nonempty in 280, always with `q ◁ W_M(g)`. So the statement is not tested by any instance.
- The conclusion itself, without the premise: the window of `AbsAt M N g` (`n = 2, 3`) is nonempty in 90 instances on the 79 sets and in 138 on the seven big sets, always with `q ◁ W_M(g)`.
- What the drop inputs give in the failing case (`weak_of_absDrop_failT`, `V3AT0SeedR2.lean`): `WkVA (v_τ(g)) (v_M(g))`, `WCSP2 M ρ g (v_τ(g))`, and `g` has no counted child in `M`.
- It is the statement of [abs-weak](../../../t0-absorb/abs-weak/README.md) at the column `g`, with the conclusion `AbsAt` alone: S2 asks for `v_N(g) ◁ v_M(g)`, which the two shapes of `abs-weak` do not give.
- Not examined: whether the premise can hold at all in an S2 configuration.
