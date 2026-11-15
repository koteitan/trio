[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# s3-comp

at a weak drop at `r`, the components of `v_τ(r)` are `0` or at most components of `v_M(r)` (`T0S3CompW`)

Status: 🚨 open

## Lemma

At a step of type `t = 0`, let `g = P_0(r)` be the bump child of `p = P_0(g)` (rows 1 and 2 of `p` are nonzero), `τ` a valuation of `T = M.take x`, and assume that the drop at `r` is weak (not `o_τ(r) ◁ o_M(r)`). Then at every level `u ≤ v_τ(r)`, every component of `v_τ(r)` is `0` or at most a component of `v_M(r)` at the same level.

Lean: `T0S3CompW`, `t0S3Sum_of_comp` (`V3AT0S3Comp.lean`), `t0SeedS3_of_comp` (`V3AT0SeedComp.lean`), `lhd_sum_weak` (`V3T0BadS3.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- The statement speaks of `M` and `M.take x` only; no valuation of `M[n]` appears.
- It gives the sum-level fact `omid + o_τ(r) ◁ o_M(r)` of S3 in the weak case (`t0S3Sum_of_comp`; the method is in the parent).
- Measured with 0 failures (`../../resid.py`, all matrices of the 79 sets below 100 MB, 5,142,121 matrices, 90,801 S3 configurations; log `../../resid_v2.log`): the drop at `r` is weak in 914 configurations, always with `r = x − 1` and `o_τ(r)` a leaf `ψ_{w′}(0)`, `w′ = v_τ(r)`; the statement holds in all 914. In the five big sets measured (`../../resid_big.log`, 65,686 S3 configurations) the drop at `r` is never weak. Graft test (`../graft_comp.py`): 2 more weak configurations, built on the 28-column matrix where `B2Step` fails and on the 39-column matrix where `AbsWN` fails; it holds in both.
- What the configurations look like (`../show_weak.py`): `r = x − 1` upgrades in `M` to an ancestor (never to `g`) and has no upgrade in `T`: `v_τ(r) = v(P_1 r) + 1`, and `v_M(r)` is `v(P_1 r)` plus the last summand of `v` of the upgrade target, which absorbs one to three summands of `v(P_1 r)`; some absorbed summand is not `◁` the absorbing term. The statement holds because the components of the absorbed summands reappear in the subscript of the absorbing term.
- [s2-comp](../../s2-weak/s2-comp/README.md) is the same statement at a child `k = x − 1` of `r`.
- Stronger statements that are false: `HUAC` (false on a standard 32-column matrix, `V3HUACFalse.lean`; there the failing column is not in an S3 configuration) and its restriction to steps `B2Step` (false on a standard 28-column matrix, `WfB2SFalse.lean`).
- What is known from the drop inputs is weaker: `WCS2 (v_M(g)) w′` bounds a component of `w′` by `ψ_{w′}(0)` or by a component of `v_M(g)`, not of `v_M(r)`.
- Not examined: why the components of the absorbed summands reappear in the absorbing term in every S3 configuration.
