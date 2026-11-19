[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# s3-seed-abs

where the drop-side absorption fails at `p` (with `g` its bump child), still `AbsAt M M[n] p` (`T0SeedAbsPW`)

Status: 🚨 open

## Lemma

At a step of type `t = 0`, let `g = P_0(r)` be the bump child of `p = P_0(g)` (rows 1 and 2 of `p` are nonzero), `τ` a valuation of `T = M.take x`, `n ≥ 2`, `σ` a valuation of `N = M[n]`. If the drop-side absorption fails at `p` (some summand `q` of `v(P_1 p)` with `W_T(p) ≤ q < W_M(p)` does not satisfy `q ◁ W_M(p)`), then `AbsAt M N p`: every summand `q` of `v(P_1 p)` with `ω² ≤ q` and `W_N(p) ≤ q < W_M(p)` satisfies `q ◁ W_M(p)`.

Lean: `T0SeedAbsPW`, `t0SeedAbsP_of_W`, `t0_mono_seedP` (`V3AT0SeedMono.lean`), `AbsDropAt`, `absAt_of_drop_mono` (`V3AT0Abs.lean`), `t0SeedS3_of_comp` (`V3AT0SeedComp.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- On the generated sets (2026-11-20; `agents/std-has-inv/t01_std_b.log`, `resid`): of the 17,929 S3 configurations of `std_b` the drop-side window is nonempty in 9, always with `q ◁ W_M` (so the premise does not hold); the window of the conclusion is nonempty in 2, always with `q ◁ W_M`.
- Where the drop-side absorption holds at `p`, `AbsAt M N p` is proved: `W_T(p) ≤ W_N(p)` (`t0_mono_seedP`), so the window of `AbsAt` lies inside the drop-side window (`absAt_of_drop_mono`). Only the failing case is left.
- One instance of the premise in the measurements (`../../resid.py`, exact `◁`, all matrices of the 79 sets below 100 MB, 90,801 S3 configurations): the drop-side window at `p` is nonempty in 31 configurations, with `q ◁ W_M(p)` in 30; the one failure is the standard 38-column matrix `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,1)(11,2,0)(9,2,1)(10,2,1)(11,1,0)(12,2,1)(11,1,0)(12,0,0)(13,1,1)(14,1,1)(10,2,0)(11,3,1)(12,3,1)(13,1,0)(14,2,1)(14,0,0)`, `p = 33`. There the failing summand is below `W_N(p)` for `n = 2, 3`, so the window of `AbsAt M N p` is empty and the statement holds. In the seven big sets (83,615 S3 configurations, `../../resid_big.log`) the drop-side window at `p` is nonempty in 9 configurations, always with `q ◁ W_M(p)`; the window of `AbsAt M N p` is nonempty in 2 instances, both with `q ◁ W_M(p)`.
- This instance is why the residual is stated with `AbsAt M N p` and not with the drop side: the drop-side absorption at the seed column of S3 is false (the parent of the parent records it as a false form).
- What the drop inputs give in the failing case (`weak_of_absDrop_failT`, `V3AT0SeedR2.lean`): `WkVA (v_τ(p)) (v_M(p))`, `WCSP2 M ρ p (v_τ(p))`, and `p` has no counted child in `M`.
- It is the statement of [abs-weak](../../../t0-absorb/abs-weak/README.md) at the column `p`, with the conclusion `AbsAt` alone: S3 asks for `v_N(p) ◁ v_M(p)`, which the two shapes of `abs-weak` do not give.
- It does not follow from the residual of `abs-weak`: in the 38-column instance the matrix has the bad shape at `p` (`BadShape1 M p` and `BadAbsShape M N ρ σ p` hold for `n = 2, 3`, checked directly), which is the first alternative there, and still `AbsAt M N p` holds only because its window is empty. So the statement needs a fact about values (the failing summand is below `W_N(p)`), not about shapes.
- Not examined: why the failing summand is below `W_N(p)`. `W_N(p)` grows with `n` towards `W_M(p)`, so for a fixed summand the window is empty for all large `n`; the statement is needed for every `n ≥ 2`.
