[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# fsd-below-shift

`fsD(X, k) ≤ σ^k(X₁)` for the argument `X` of `o_A(r)` (`UpgARes`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

`A` standard of type 2 with last column `x`, `P_0(x) = P_2(x) = r`, and `x − 1` upgrades to `x` (the class upg). Let `T = A.take x` with valuation `τ`, `V = v_A(r)`, `σ = sh V (V + 1)`, `X₁` the argument of `o_T(r)` (`t2X1 A r L τ`), and `o_A(r) = ψ_V(X)`. Then

- `X ≠ 0` and `X` is not a successor,
- `fsD(X, k) ≤ σ^k(X₁)` for every `k`.

Lean (namespace `Ytosk.ALbU`): `UpgARes` (`V3ALbUBase.lean`); `upgARes_all`, `upgARes_holds` (`V3ALbUTop.lean`); `upgARes_of_ot`, `upg_virt`, `virt_eqs`, `nuS` (`V3ALbUVirt.lean`); `oRhs_sh`, `vRhs_sh_upg`, `vRhs_sh_bump`, `bumpTerm_sh`, `add_succ_absorb`, `spArg_lev`, `fsD_add_w_le` (`V3ALbUStep.lean`); `chgX_sub`, `off_chain`, `chain_high`, `tvis_of`, `fix_o`, `fix_v` (`V3ALbUFix.lean`); `upg_sub_engine` (`V3ALbUSub.lean`)

## Tree

No children. This lemma is a leaf.

Depends on (not a child): [std-has-inv](../../../../../std-has-inv/README.md)

## Points

- **Proved** (`leanman check` exit 0; axioms `propext`, `Classical.choice`, `Quot.sound`): `upgARes_all : (Inv3V3 of every standard matrix) → T2AtV3 UpgARes`. `T2AtV3` supplies the context `StepCtx3` of the order side (`ctx3` builds it from `HDropV3`, `HFrameV3`). No work is left in this directory.
- Method: a virtual valuation. For `m ≥ 0`, `ν_m = nuS C V ρ τ m` is `σ^m ∘ τ` on the chain `C` strictly inside the subtree of `r` (the calls at the columns `r < i < x` that reach `o(x − 1)` in `T`; `shIt` for `o`, the iterate `shfIt` of `shf` for `v`) and `ρ` elsewhere. It is not the valuation of a matrix.
  - Base `(o, x − 1)`: `ρ.o(x − 1) = Ω_{V + ω}`, `ν_m.o(x − 1) = Ω_{V + m + 1}`. `fsD(V + ω, k) ≤ V + k` (`fsD_add_w_le`), so the sandwich holds with `m = k − 1` for `k ≥ 1`, and strictly with `m = 0` for `k = 0`. No case distinction on the finite part of `V` is needed.
  - `virt_eqs`: `ν_m` satisfies the equations of `A` at the other calls of the chain, by induction on `m` with the step lemmas of `V3ALbUStep.lean` (built on `sf_psi_sh_gt`, `shf_add_last`, `shf_add_omega`, `sh_sumN`, `sh_omega` of `V3SubstC.lean`). The inputs off the chain are fixed by `σ`: `fix_o`, `fix_v`, from `sv_main` (`V3SVFix.lean`: a visible column of `T` is fixed by `σ` or it is in `ChgX A x`), `chgX_sub` (a call of `ChgX A x` before `x` is on the chain or is `(v, x − 1)`) and `chain_high` (the chain columns are in the high region `HighD`, so they and their children are visible).
  - At a `v` call whose row-1 parent is `r`, `f(V) = V + 1 ≠ V`. The `+ 1` is absorbed: the added summand is a single term `≠ 1` (`add_succ_absorb`); for an upgrade frame the target has row 2 equal to 1, so the last summand of its `v` is `ω^(…)` (`hlastk` in `virt_eqs`).
  - At `r` the level is `V` itself: `spArg V 0 (σ S) = σ(spArg V 0 S)` because every summand of `S` is at least `Ω_{V+2}` (`spArg_lev` and `sh_spArg`). So the argument of `r` computed from `ν_m` is `σ^m(X₁)`.
  - `upg_virt`: `upg_sub_engine` (the engine `lb_engine_chain'` of `engine-on-call-set` on the chain `ES` from `(o, x − 1)` up to `(o, r)`) gives the sandwich at `(o, r)` against `ψ_V(σ^m(X₁))`.
  - `upgARes_holds`: the standard form of `ψ_V(σ^m(X₁))`, needed by the engine, is that of the value of `r` in `A[m + 1]` (`seed_r_value_svV3` and `Good3` of the expansions).
- Measured with 0 failures on all 86 sets, at most 20,000 matrices each, 21,978 instances, `k = 0 … 6` (`../probe_res.py`, fields U1 and U2).
- Measured exact form (same run): with `J` the number of trailing ones of `V` and `E_k = fsD(X, k)`: `E_k ≤ X₁` for `k ≤ J + 1`, `E_{J+1} = X₁`, and `E_{k+1} = σ(E_k)` for `k ≥ J + 1`. Every `E_k` is in standard form. The Lean proof does not use the exact form.
- False form: the relation of the engine at the calls between `x − 1` and `r` for the pair `(A, A[n])` (see the parent). The old value has to be compared with the shifted value `σ^m ∘ τ`, not with the value of the same column in `A[n]`.
