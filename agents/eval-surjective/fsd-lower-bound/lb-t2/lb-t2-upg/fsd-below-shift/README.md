[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# fsd-below-shift

`fsD(X, k) ≤ σ^k(X₁)` for the argument `X` of `o_A(r)` (`UpgARes`)

Status: 🚨 open

## Lemma

`A` standard of type 2 with last column `x`, `P_0(x) = P_2(x) = r`, and `x − 1` upgrades to `x` (the class upg). Let `T = A.take x` with valuation `τ`, `V = v_A(r)`, `σ = sh V (V + 1)`, `X₁` the argument of `o_T(r)` (`t2X1 A r L τ`), and `o_A(r) = ψ_V(X)`. Then

- `X ≠ 0` and `X` is not a successor,
- `fsD(X, k) ≤ σ^k(X₁)` for every `k`.

Lean: `Ytosk.ALbU.UpgARes` (`V3ALbUBase.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Measured with 0 failures on all 86 sets, at most 20,000 matrices each, 21,978 instances, `k = 0 … 6` (`../probe_res.py`, fields U1 and U2).
- Measured exact form (same run): with `J` the number of trailing ones of `V` and `E_k = fsD(X, k)`: `E_k ≤ X₁` for `k ≤ J + 1`, `E_{J+1} = X₁`, and `E_{k+1} = σ(E_k)` for `k ≥ J + 1`. Every `E_k` is in standard form.
- False form: the relation of the engine at the calls between `x − 1` and `r` for the pair `(A, A[n])` (see the parent). The lower bound has to be compared with a shifted value, not with the value of the same column in `A[n]`.
- Route (not carried out in Lean). For `m ≥ 0` let `ν_m` be the valuation that is `σ^m ∘ τ` on the chain `ES` inside the subtree of `r` (`shIt` for `o`, the iterate of `shf` for `v`) and `ρ` elsewhere. Then
  - base `(o, x − 1)`: `ρ.o(x − 1) = Ω_{V + ω}`, `ν_m.o(x − 1) = Ω_{V + m + 1}`; `fsD(V + ω, k) ≤ V + k` (`fsD_add_w_le`), so the sandwich holds with `m = k − 1` for `k ≥ 1`, and strictly with `m = 0` for `k = 0`;
  - `ν_m` satisfies the equations of `A` at the other calls of the chain: by induction on `m` with the commutation lemmas `sf_psi_sh_gt`, `shf_add_last`, `shf_add_omega`, `sh_sumN`, `sh_omega` (`V3SubstC.lean`), provided the inputs off the chain are fixed by `σ`. This is `sv_main` (`V3SVFix.lean`): a visible column of `T` is fixed by `σ` or it is in `ChgX A x`. At a `v` call whose row-1 parent is `r` the `+ 1` of `V + 1` is absorbed (the last summand is at least `ω`);
  - `upg_sub_engine` (`V3ALbUSub.lean`) then gives `fsD(o_A(r), k) ≤ ν_m.o r`, and `ν_m.o r = ψ_V(σ^m(X₁))` (`sh_spArg` at the level `V`, the summands of `X₁` are at least `Ω_{V+2}`).
- What this route still needs: the chain columns inside the subtree are in the high region (`HighD`, `high_v`), the calls of `ChgX A x` before `x` are the chain and `(v, x − 1)`, and the bookkeeping of the iterates.
