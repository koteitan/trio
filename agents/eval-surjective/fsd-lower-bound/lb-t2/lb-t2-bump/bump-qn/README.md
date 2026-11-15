[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-qn

`HCntRoot2` on class bump when `q` is the last counted child of `r` (`HCntRoot2BumpQn`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

Class bump, sub-class qn (`SubQn A`): `x` is the bump child of `q = P_0(x)`, and `q` is the last counted child of the bad root `r = P_2(x)` (`CL A r = Lc ++ [q]`). Then for `N = A[k+2]` and the last root `Rt`: `fsD(o_A(Rt), k) ≤ o_N(Rt)`.

`hCntRoot2BumpQn_of` proves it from `HDropV3`, `HFrameV3`, `T2BelowAtV3U2`, `HCanon` and `Inv3V3` of every standard matrix. `hCntRoot2BumpQn_res` proves it from the 17 order residuals of the top theorem.

Lean: `ALbB.SubQn`, `ALbB.HCntRoot2BumpQn`, `ALbB.hCntRoot2BumpQn_of` (`V3ALbBMain.lean`); `ALbB.base_qn` (`V3ALbBBase.lean`); `ALbB.fsD_lt_tqN` (`V3ALbBTerm.lean`); `ALbB.hCntRoot2BumpQn_res` (`V3ALbBWire.lean`)

## Tree

No children. This lemma is a leaf.

Depends on (not a child): [std-has-inv](../../../../../std-has-inv/README.md)

## Points

- No work is left in this directory. The open hypotheses are leaves of `std-has-inv`: `t2-below` (`T2BelowAtV3U2`: the upper bound at the base), `sibling-v-le` (`HSibColV3`, which gives `HCanon`), `frame-holds`, `drop-keeps-inv`, and `Inv3V3` of every standard matrix.
- Base `(o, r)`, old value: `o_A(r) = ψ_V(B + Ω_s)` with `V = v(r)`, `B` the state of `r` before `q`, `s = v_A(q) = V + ω^(S+1)` (`leaf_M_side`, `qn_take_t1LV3`; `o_A(q) = Ω_s` since `CL A q = []`).
- Base `(o, r)`, new value: `o_{A[n]}(r) = ψ_V(B + Ω_{t_{n−1}})` with `t_0 = t_1 = V + ω_T` (from `A.take x`), `t_{j+1} = shf V s′ (t_j)`, `s′ = v_N(q) = V + ω^S` (`seed_r_value_qnV3`, `V3SeedPF.lean`). It needs `QNRel`: the fields `Bc` and `base` are proved (`qn_Bc`, `qnRelR3_holds`), the field `σB` needs `unc`, which comes from `HCanon` (`qnUncRes_of_canonical`).
- Term lemma `fsD_lt_tqN`: for `V < t_0`, `fsD(V + ω^(S+1), k) < t_{k+1}`. Parts: `step_le_shf` (`V + ω^S·(j+1) ≤ shf V s′ (V + ω^S·j)`), `tqN_gt` (`V + ω^S·j < t_j`, since `shf` is strictly monotone above `V`), `fsD_add_omega_succ_le` (`fsD(V + ω^(S+1), k) ≤ V + ω^S·k`; equality fails when the sum absorbs a tail of `V`). `t_k` is already enough (`fsD_lt_tqN'`); the value has `t_{k+1}`. Brute force before Lean: `../test_tq.py`, sizes of `V`, `S`, `t_0` up to 5, 5, 4: 0 exceptions in 3,349,680 instances (`../test_tq_554.log`).
- `base_qn`: `fsD(o_A(r), k) < o_{A[k+2]}(r)`, strictly (so it serves `k = 0`), and `o_A(r) = ψ_V(X)` with `X ≠ 0` not a successor.
- The chain above the base: `t2_engine_bump` (see the points of the parent).
- If `Rt = r`, the base is the conclusion. Otherwise `r` has a row-0 parent, which the shape lemmas need.
- Measured (`../bump-c/p5_cbase.py` with `QN=1`; the 80 sets below 100 MB capped at 6,000; `n = 2 … 5`): 31,510 instances of qn, 0 failures of the strict lower bound, of the upper bound and of the form of `o_A(r)` at the base. `../p4_b1.py` (4 sets, 989 instances): the frame of `r` is unchanged in `N`, it triggers on the new side, and the head of the new argument of `o_N(q)` is `Ω_{U_n}` or larger (`U_j = fsD(v_A(q), j)`).
