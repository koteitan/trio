[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2-upg

`HCntRoot2` when `x − 1` upgrades to `x`

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

Class upg (`UpgCls A`): the last column `x` is not the bump child of `q = P_0(x)`, and `x − 1` upgrades to `x` (`upg A (x − 1) = some x`). Then `q = P_2(x) = r` (the bad root), and the only base call is `(o, r)`. For `N = A[k + 2]`:

`fsD(o_A(r), k) < o_N(r) ≤ o_A(r)`,

the calls above `(o, r)` form a chain with unchanged frames, and `fsD(o_A(Rt), k) ≤ o_N(Rt)` at the last root `Rt`. `HCntRoot2Upg` is `WfCofC3.HCntRoot2` with the hypothesis `UpgCls A` added.

Lean (namespace `Ytosk.ALbU`): `hCntRoot2Upg_holds`, `upgARes_all` (`V3ALbUTop.lean`); `HCntRoot2Upg`, `hCntRoot2Upg_of`, `t2_engine_upg` (`V3ALbUMain.lean`); `UpgCls`, `BumpCls`, `CntCls`, `cls_exhaustive`, `cnt_no_upg`, `upg_ctx`, `UpgARes`, `base_upg` (`V3ALbUBase.lean`); `hCntRoot2Upg_res`, `HCntRoot2On`, `hCntRoot2_of_cls`, `cnt_cls_parts` (`V3ALbUWire.lean`)

## Tree

- 🟡 [fsd-below-shift](fsd-below-shift/README.md) — `fsD(X, k) ≤ σ^k(X₁)` for the argument `X` of `o_A(r)` (`UpgARes`)

Depends on (not a child): [std-has-inv](../../../../std-has-inv/README.md)

## Points

- **Proved** (`leanman check` exit 0 on every file; axioms `propext`, `Classical.choice`, `Quot.sound`): `hCntRoot2Upg_holds : HDropV3 → HFrameV3 → T2AtV3 T2BelowAtV3U2 → (Inv3V3 of every standard matrix) → HCntRoot2Upg`. Every hypothesis is an order residual (`drop-keeps-inv`, `frame-holds`, `t2-below`, `std-has-inv`). `hCntRoot2Upg_res` derives it from the 17 order residuals of `translation_surj_res39`. No work is left in this directory.
- For the assembly of `HCntRoot2`: `hCntRoot2_of_cls : HCntRoot2On BumpCls → HCntRoot2On UpgCls → HCntRoot2On CntCls → HCntRoot2` (`HCntRoot2On P` is `HCntRoot2` with the hypothesis `P A`; `HCntRoot2Upg` is `HCntRoot2On UpgCls`). `cnt_cls_parts` shows that `CntCls A` gives the two parts of the class cnt of `lb-t2-cnt` (`x` is not the bump child of its parent, no column upgrades to `x`).
- Class predicate. `tmp/claude/t2base.py` assigns: bump if `col x = bump q`; else upg if `upg(x − 1) = x`; else cnt. In Lean: `BumpCls A` = "`∃ q`, `P_0(x) = q` and `col x = bump q`"; `UpgCls A` = `¬ BumpCls A` and `upg A (x − 1) = some x`; `CntCls A` = `¬ BumpCls A` and `upg A (x − 1) ≠ some x`. `cls_exhaustive` proves that they are exhaustive. Measured (`probe_cls.py`, 4 sets, at most 6,000 matrices each; 4,378 matrices of type 2): bump 772, upg 270, cnt 3,336; "bump" and "`upg(x − 1) = x`" never hold together (also 0 of 21,978 in `probe_res.py`). `x` is counted at `q` in `A` exactly in the class cnt (`x` is a leaf, so it is topped; it is uncounted iff it is the bump child or the target of an upgrade). The class is not empty: an `example` in `V3ALbUWire.lean`.
- Structure of the class (`probe_cls.py`, `probe_base.py`, 270 instances, 0 exceptions): `q = P_0(x) = P_1(x) = P_2(x) = P_1(x − 1)`, `e2(q) = 0`, `q ≠ x − 1`, `P_0(x − 1) ≠ q`. The children of `q` end with `[…, c, x]`, where `c` is the last counted child of `q` in `A` and `x − 1` lies below `c`. `x` is not counted at `q` in `A`. This is the case "sv" of the order side (`V3T2SeedSV.lean`, `V3PSeedSVG.lean`, `V3SVFlow*.lean`, `V3SVFix.lean`). In Lean `q = r` is `upg_ctx` (`t2_qn_struct`).
- **False form: `(v, x − 1)` and `(o, x − 1)` are not bases.** `v_A(x − 1) = v(q) + ω` and `v_N(x − 1) = v(q) + 1` for every `n`. So `fsD(v_A(x − 1), k) = B + k ≤ v_N(x − 1)` fails for `k ≥ 2` (`B` is `v(q)` without its finite part). Measured at `n = 4` (`k = 2`): the lower bound at `(v, x − 1)` and at `(o, x − 1)` fails in 251 of 270 instances; it holds in all for `n = 2, 3` (the earlier measurement stopped at `n = 3`). Smallest counterexample: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(1,1,1)`, `n = 4`: `v_A(6) = ω`, `fsD(ω, 2) = 2`, `v_N(6) = 1`. The relation of the engine does not hold on the calls between `x − 1` and `q` for the pair `(A, A[n])`; the base is `(o, q)` alone.
- **Exact form of the new value** (`probe_base.py`, 270 instances, `n = 2 … 5`; `probe_res.py`, 21,978 instances; 0 exceptions). Let `V = v(q)`, `σ = sh V (V + 1)`, `T = A.take x`, `X₁` the argument of `o_T(q)`, `X_A` the argument of `o_A(q)`, `E_k = fsD(X_A, k)`, `J` the number of trailing ones of `V`. Then
  - `o_{A[n]}(q) = ψ_V(σ^{n−1}(X₁))` for `n ≥ 2`. In Lean this is `seed_r_value_svV3` (`V3SeedPF.lean`), with `SVRel` from `sv_rw_ofV3` and `t2SVStrict_holds`;
  - `E_{J+1} = X₁`, and `E_{k+1} = σ(E_k)` for `k ≥ J + 1`. Hence `o_{A[n]}(q) = fsD(o_A(q), n + J)` exactly;
  - in `N`: `CL_N(q) = CL_A(q) ++ [x]`, the values of the earlier counted children are those of `T`, `v_N(x) = V + 1`, the argument of `o_N(x)` is `σ(X_{n−1})`, and the frame of `x` at `q` always triggers.
- How the proof goes.
  1. `base_upg`: `o_{A[k+2]}(r) = ψ_V(σ^{k+1}(X₁))`, `σ^k(X₁) < σ^{k+1}(X₁)` (`t2SVStrict_holds`, `sh_lt_sh`) and `fsD(X_A, k) ≤ σ^k(X₁)` (`UpgARes`, the child) give the strict lower bound at `(o, r)`. Strictness is needed for `k = 0`.
  2. The upper bound at `(o, r)`: the second field of `T2BelowResXU2` (`V3T2BelowNarrow.lean`) at the seed `p = r` (`T2Seed M r L r` holds by its first alternative, since `P_0(x) = r`): `Lhd z (σ.o r) (ρ.o r)`. It comes from the order residual `T2BelowAtV3U2` (`t2-below`).
  3. `t2_engine_upg`: the chain above `(o, r)` with the engine `lb_chain_fsD` of `engine-on-call-set` (`V3ALbESet.lean`). The set is `EU M r L b i`: the call `(b, i)` reaches `o(x − 1)` in `T = A.take x`, and `i < r` or it is `(o, r)`. `T` has type 1 with last column `x − 1` and bad root `r`, so the shape lemmas `hOS_t1`, `dv_shape`, `not_depX_v_r1`, `dep_anc_x` apply to `T`; the columns before `r` have the same children, counted children and upgrades in `A`, `T` and `N` (`sv_cnt`, `children_N2`, the `take` lemmas). Off the set, `N` has the values of `A` at the columns `≤ r` (`agree_off_at`).
- `lb_engine_gen` does not fit this class: it is tied to `DepX A x` (the calls that reach `o(x)`), and here `x` is not counted at `q`, so `DepX A x` contains only `(o, x)`.
- Measured, all 86 sets, at most 20,000 matrices each (`probe_res.py`; logs `probe_res_small_cap20000.log`, `probe_res_big_cap20000.log`): 276,451 matrices of type 2, 21,978 of class upg; the strict lower bound and the upper bound at `(o, q)` for `n = 2, 3, 4`, `UpgARes`, and the exact forms: 0 failures.
- Probes in this directory: `probe_cls.py` (classes, bounds at `x − 1` and `q`), `probe_base.py` (the frame of `q` in `N`), `probe_res.py` (the residual `UpgARes` and its parts), `show1.py` (prints the values of one matrix).
