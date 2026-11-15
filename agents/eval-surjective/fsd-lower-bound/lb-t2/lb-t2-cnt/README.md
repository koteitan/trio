[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2-cnt

`HCntRoot2` when `x` is a counted child of `q = P_0(x)`

Status: 🚨 open

## Lemma

Class cnt: the last column `x` is not the bump child of `q = P_0(x)`, and no column upgrades to `x` (then `x` is a counted child of `q`). Claim: for `A` as in `HCntRoot2` and in this class, `fsD(o_A(Rt), k) ≤ o_N(Rt)` with `N = A[k + 2]`.

The base call is `(o, q)`: the relation (`fsD(old, k) ≤ new ≤ old`, strict for `k = 0`) holds there, and the calls above `(o, q)` form a chain with unchanged frames.

Lean: `ALbC.seqS`, `ALbC.seqS_lb`, `ALbC.fsD_base_lt` (`V3ALbCTerm.lean`); `ALbC.seed_r_value_cnt`, `ALbC.base_cnt` (`V3ALbCBase.lean`); the engine step and the class theorem are in progress (`V3ALbCMain.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Class assignment of `tmp/claude/t2base.py`: bump if `col x = bump q`; otherwise upg if `upg(x − 1) = x`; otherwise cnt. Measured (`probe_cnt.py`, std_a and graftA, at most 6,000 matrices each): cnt 2,155, bump 1,330, upg 103. In cnt and upg `q = r` always; in bump `q ≠ r` always. In Lean: `t2_qn_struct` (`V3InvT2.lean`) proves that `q ≠ r` implies `col x = bump q`, so class cnt has `q = r = P_2(x)`.
- Class predicate used in Lean (the three classes are exhaustive with it): `∀ q, par A 0 x = some q → col A x ≠ bump A q` and `∀ i, upg A i ≠ some x`.
- The case `q = r` without an upgrade into `x` is the "main case" of the October files: `V3T2M.lean` (`t2_off`, `depS_iff_depX`, `children_N2`, `counted_N2`, `CL_N2`, `topped_N2`, `upg_N2_pre`), `V3T2S.lean` (`upg_N2_xm1`), `V3T2D.lean` (`hOS_t1X`, `dv_shapeX`, `dep_anc_xG`). The frames before `x` are the same in `N` and `A`; outside the calls that reach `o(x)` the values are the same.
- Base `(o, r)`, old value: `o_A(r) = ψ_V(B + Ω_{V+ω})`, `V = v(r)`, `B` = the state of `r` before `x`, every summand of `B` is `≥ Ω_{V+ω}` (`qr_M_side`, `v_x_qr`). So `fsD(o_A(r), k) = ψ_V(B + Ω_{fsD(V+ω, k)})` and `fsD(V + ω, k) ≤ V + k` (`fsD_add_w_le`; `add` may absorb a finite tail of `V`, so equality with `V + k` fails: 155 of 2,155 measured).
- Base `(o, r)`, new value: `o_{A[n]}(r) = ψ_V(Z_{n−2})` with `Z_0 = step_V(B, V + 1, W_1)`, `Z_{k+1} = step_V(B, V + 1, σ(Z_k))`, `σ = σ_{V, V+1}` (`seed_r_value_cnt`, from the existing recursion `o_r_level_qrV3`). The existing closed form `seqZ_form` (`Z_k = B + ψ_{V+k+1}(σ^k W_1)`) needs `¬ B < W_1` (`QRRel.w1`), which depends on the open lemma `qr-no-switch`. It is not needed: `seqS_lb` proves `B + Ω_{V+k+1} ≤ Z_k` with or without a trigger at level 0 (if `B < W_1`, then `Z_0 = H(V + 1, W_1) > B` and every summand of it is `≥ ψ_{V+1}(W_1)`; above level 0 the trigger always fires and `y ≤ H(s, y)`).
- `base_cnt` (proved, `V3ALbCBase.lean`): `fsD(o_A(r), k) < o_{A[k+2]}(r)`, strictly, for every `k`; and `o_A(r) = ψ_V(X)` with `X ≠ 0` not a successor. Hypotheses: `Inv3W`, `StepCtx3` of `A`, and `Good3` of every `A[m]`, `m ≥ 1`.
- Measured (`probe_cnt.py`, same sets, `n = 2, 3, 4`, 6,465 instances, 0 failures each): `B + Ω_{V+n−1} ≤ arg o_N(r)`; the closed form "`B` is a prefix of the new argument"; the strict lower bound and the strict upper bound at `r`; the lower bound at the last root.
- Upper bound at the base: the second field of `T2BelowResXU2` (`T2BelowAtV3U2`, open lemma `t2-below`): `o_N(p) ◁ o_M(p)` at the seed `p`, and the seed is `r` when `q = r` (`T2Seed`).
