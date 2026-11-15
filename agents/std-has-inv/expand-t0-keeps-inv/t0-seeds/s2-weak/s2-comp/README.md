[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# s2-comp

the components of `v_τ(k)` at a weakly changed child `k` of `r` are `0` or at most components of `v_M(k)` (`T0S2CompW`)

Status: 🚨 open

## Lemma

At a step of type `t = 0`, let `r` be the bump child of `g = P_0(r)` (rows 1 and 2 of `g` are nonzero), `τ` a valuation of `T = M.take x`, and `k < x` a child of `r` with `o_τ(k) ≠ o_M(k)` and not `v_τ(k) ⊴ v_M(k)`. Then at every level `u ≤ v_τ(k)`, every component of `v_τ(k)` is `0` or at most a component of `v_M(k)` at the same level.

Lean: `T0S2CompW`, `t0S2SumW_of_comp`, `lhd_sum_omega_weak`, `comps_omega_le` (`V3AT0S2Comp.lean`), `t0SeedS2_of_comp` (`V3AT0SeedComp.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- The statement speaks of `M` and `M.take x` only; no valuation of `M[n]` appears.
- It gives the sum-level fact `ω^{G0} + ω^{G0′} ◁ ω^{G0+1}` of S2 in the weak case (`t0S2SumW_of_comp`; the method is in the parent).
- Measured with 0 failures (`../s2_target.py`, all matrices of the 79 sets below 100 MB, 5,142,121 matrices, 139,963 S2 configurations; log `../s2_target_full.log`): 9,388 configurations with a weakly changed child, the statement holds in all. In the seven big sets (`../../resid_big.log`, 125,242 S2 configurations) no child of `r` changes weakly. Graft test (`../../s3-weak/graft_comp.py`): 2 more configurations, built on the 28-column matrix where `B2Step` fails and on the 39-column matrix where `AbsWN` fails; it holds in both.
- What the configurations look like (the same measurement): the weak child is `x − 1`; it upgrades in `M` to an ancestor `t` above `g` and has no upgrade in `T`; `v_M(k) = v_M(t)`; `o_τ(k)` is a leaf. In the examples `v_τ(k) = v(P_1 k) + 1`, and `v_M(k)` is `v(P_1 k)` plus the bump term of `t`, which absorbs summands of `v(P_1 k)`; so the statement says that the components of the absorbed summands are `0` or reappear among the components of what is left. Example: `v(P_1 k) = ω + 1`, bump term `ψ_{ω+1}(1)`, `v_M(k) = ψ_{ω+1}(1)`, `v_τ(k) = ω + 2`; the component `1` of the absorbed `ω` is in the subscript `ω + 1`.
- [s3-comp](../../s3-weak/s3-comp/README.md) is the same statement at the column `r` itself.
- Stronger statements that are false: `HUAC` (the components of `v(P_1 n)` are bounded by those of `v(n)` whenever `n` upgrades to an ancestor; false on a standard 32-column matrix, `V3HUACFalse.lean`) and its restriction to steps `B2Step` (false on a standard 28-column matrix, `WfB2SFalse.lean`). The present statement restricts to the S2 configuration (the parent `r` of `k` is a bump child) and to the weak case.
- What is known from the drop inputs is weaker: `WCSP2 M ρ k (v_τ(k))` bounds a component of `v_τ(k)` by `ψ_{v_τ(k)}(0)` or by a component of `v_M(r)`. The first alternative is not enough for the sum-level fact (see the parent).
- Not examined: why the components of the absorbed summands reappear. In the examples they are in the subscript of the bump term of `t`, which is the subscript of the first value under the first bump child of `t`.
