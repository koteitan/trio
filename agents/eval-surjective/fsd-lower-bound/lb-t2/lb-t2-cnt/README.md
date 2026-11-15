[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2-cnt

`HCntRoot2` when `x` is a counted child of `q = P_0(x)`

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

Class cnt (`ClsCnt A`): the last column `x` is not the bump child of its parent `q = P_0(x)`, and no column upgrades to `x`. Then `x` is a counted child of `q` (`clsCnt_counted`).

`HCntRoot2Cnt` is `WfCofC3.HCntRoot2` with the hypothesis `ClsCnt A` added after `lastTy A = 2`: for `A` standard (`≠ SRO`, `≠ []`) of type 2 in class cnt, `N = A[k + 2]`, and the last root `Rt`,

`fsD(o_A(Rt), k) ≤ o_N(Rt)`.

`hCntRoot2Cnt_of` proves `HCntRoot2Cnt` from `HDropV3`, `HFrameV3`, `T2BelowAtV3U2` (at every `StepCtx3` of type 2) and `Inv3V3` of every standard matrix. `hCntRoot2Cnt_res` proves it from the 17 order residuals of the top theorem.

Lean: `ALbC.ClsCnt`, `ALbC.HCntRoot2Cnt`, `ALbC.hCntRoot2Cnt_of`, `ALbC.t2_engine_cnt`, `ALbC.clsCnt_of_not`, `ALbC.clsCnt_counted`, `ALbC.HCntRoot2Rest`, `ALbC.hCntRoot2_of_classes` (`V3ALbCMain.lean`); `ALbC.seed_r_value_cnt`, `ALbC.base_cnt` (`V3ALbCBase.lean`); `ALbC.seqS`, `ALbC.seqS_lb`, `ALbC.fsD_add_w_le`, `ALbC.fsD_base_lt`, `ALbC.app_le_of_lt_ge` (`V3ALbCTerm.lean`); `ALbC.hCntRoot2Cnt_res` (`V3ALbCWire.lean`)

## Tree

No children. This lemma is a leaf.

Depends on (not a child): [std-has-inv](../../../../std-has-inv/README.md) — `Inv3V3` of every standard matrix, and directly [frame-holds](../../../../std-has-inv/frame-holds/README.md) (`HFrameV3`), [drop-keeps-inv](../../../../std-has-inv/drop-keeps-inv/README.md) (`HDropV3`), [t2-below](../../../../std-has-inv/expand-t2-keeps-inv/t2-below/README.md) (`T2BelowAtV3U2`)

## Points

- No work is left in this directory. All four Lean files are green (`leanman check`, exit code 0), and `#print axioms` of `hCntRoot2Cnt_of` and `hCntRoot2Cnt_res` shows `propext`, `Classical.choice`, `Quot.sound`.
- The classes. `tmp/claude/t2base.py` assigns: bump if `col x = bump q`; otherwise upg if `upg(x − 1) = x`; otherwise cnt. In Lean, `ClsCnt A` is `(∀ q, par A 0 x = some q → col A x ≠ bump A q) ∧ (∀ i, upg A i ≠ some x)` with `x = A.length − 1`. `clsCnt_of_not`: "not bump and `upg A (x − 1) ≠ some x`" implies `ClsCnt A` (an upgrade into the last column comes from `x − 1`, by `upg_spec`). `hCntRoot2_of_classes`: `HCntRoot2Cnt` and `HCntRoot2Rest` (the statement for "bump or `upg A (x − 1) = some x`") give `WfCofC3.HCntRoot2`. The class is not empty: `(0,0,0)(1,1,1)` (an `example` in `V3ALbCMain.lean`).
- In class cnt, `q = r = P_2(x)`. In Lean: `t2_qn_struct` (`V3InvT2.lean`) proves that `q ≠ r` implies `col x = bump q`. Measured (`probe_cnt.py`, 79 sets below 100 MB, at most 6,000 matrices each; log `probe_cnt_79sets_cap6000.log`): cnt 56,941, bump 37,511, upg 9,186; `q = r` in every cnt and upg instance, `q ≠ r` in every bump instance.
- The case "`q = r`, no upgrade into `x`" is the "main case" of the October files. Used as they are: `V3T2M.lean` (`t2_off`, `depS_iff_depX`, `children_N2`, `counted_N2`, `topped_N2`, `upg_N2_pre`), `V3T2S.lean` (`upg_N2_xm1`), `V3T2D.lean` (`hOS_t1X`, `dv_shapeX`, `dep_anc_xG`). The frames before `x` are the same in `N` and `A`; outside the calls that reach `o(x)` the values are the same.
- Engine: `lb_engine_gen` fits this class. `t2_engine_cnt` uses it with scope `X = x`, `Bo = {r}`, no `v` base, `ρN = σ`. The glued valuation equals `σ` on every column. `(v, x)` is not in the dependency set (`depX_rk`). The engine of `engine-on-call-set` was not needed.
- Base `(o, r)`, old value: `o_A(r) = ψ_V(B + Ω_{v(x)})`, `V = v(r)`, `v(x) = V + ω`, `B` = the state of `r` before `x`, every summand of `B` is `≥ Ω_{v(x)}` (`qr_M_side`, `v_x_qr`). So `fsD(o_A(r), k) = ψ_V(B + Ω_{fsD(V+ω, k)})`.
- False form: `fsD(V + ω, k) = V + k`. The sum `V + ω` is `add`, which absorbs a finite tail of `V`. Smallest measured example: `(0,0,0)(1,1,1)(1,1,0)(2,2,1)` (`V = 1`, `v(x) = ω`); 4,672 of 56,941 instances. What holds and is used: `fsD(V + ω, k) ≤ V + k` (`fsD_add_w_le`).
- Base `(o, r)`, new value: `o_{A[n]}(r) = ψ_V(Z_{n−2})` with `Z_0 = step_V(B, V + 1, W_1)`, `Z_{k+1} = step_V(B, V + 1, σ(Z_k))`, `σ = σ_{V, V+1}`, `W_1` from `A.take x` (`seed_r_value_cnt`, by induction on `n` from the existing `o_r_level_qrV3`).
- Route not taken: the existing closed form `seqZ_form` (`Z_k = B + ψ_{V+k+1}(σ^k W_1)`, `seed_r_value_qrV3`) needs `¬ B < W_1` (`QRRel.w1`), which is derived from the open lemma `qr-no-switch` (`qr_w1_of`). The lower bound does not need it: `seqS_lb` proves `B + Ω_{V+k+1} ≤ Z_k` with or without a trigger at level 0. If `B < W_1`, then `Z_0 = H(V + 1, W_1) ≥ W_1 > B` and every summand of `Z_0` is `≥ ψ_{V+1}(W_1)`, so `B + Ω_{V+1} ≤ Z_0` (`app_le_of_lt_ge`). Above level 0 the trigger always fires, and `y ≤ H(s, y)` (`le_H`) with the monotonicity of `σ` gives the step.
- `base_cnt`: `fsD(o_A(r), k) < o_{A[k+2]}(r)`, strictly, for every `k` (so `k = 0` is covered), and `o_A(r) = ψ_V(X)` with `X ≠ 0` not a successor. Hypotheses: `Inv3W`, `StepCtx3` of `A`, and `Good3` of every `A[m]`, `m ≥ 1`. No residual of the order side is used for the lower bound.
- Upper bound at the base: the second field of `T2BelowResXU2` (`T2BelowAtV3U2`): `o_N(p) ◁ o_M(p)` at every seed `p`; for `q = r` the seed is `r` (`T2Seed`). Only the first component (`o_N(r) < o_M(r)`) is used.
- Measured (`probe_cnt.py`, the 79 sets, `n = 2, 3, 4`, 170,823 instances, 0 failures each): `B + Ω_{V+n−1} ≤ arg o_N(r)` (field `J`); "`B` is a prefix of the new argument, followed by one summand" (field `B-prefix`, the closed form); the strict lower bound and the strict upper bound at `r`; the lower bound at the last root.
- The hypotheses `SuccAt a b tA` and "no later column has row 0 equal to 0" of `HCntRoot2` are not used in this class.
- Reusable for the other classes: `fsD_add_w_le` and `fsD_base_lt` (the successor point `ω` of `v(x)`), `app_le_of_lt_ge`, `hCntRoot2_of_classes`.
