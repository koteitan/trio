/-
**t2-below, the seed part, case sv: `SeedRel` from a closed form (2026-11-16).**

In the case sv (`q = r`, `x − 1` upgrades to `x`) the value of the seed in `N = M[n]` is known in closed form:
`o_N(r) = ψ_V(σ^{n−1}(X₁))` with `σ = sh V (V+1)` and `X₁` the argument of `o(r)` in `M.take x`
(`seed_r_value_svV3`; its input `SVRel` is proved in the step context by `sv_rw_ofV3` and `t2SVStrict_holds`, and the
decrease of the counted children of `r` in `N` by `seed_dec_notC`).  So `SeedRel` at every valuation of every `M[n]`
follows from `SVClosed`: the fields of `SeedRel` for the iterates `σ^k(X₁)`, `k ≥ 1`, against the argument `X` of
`o_M(r)`.  `SVClosed` speaks of `M` and `M.take x` only.
`T2BelowSeedAtF` is the seed residual with this form in the case sv; `t2Below_of_seedF_absW` is the entry.
-/
import Ytosk.V3ABlwAbs

namespace Ytosk.ABlw
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The `k`-th iterate of the shift `sh V (V+1)` on the argument of `o(r)` in `M.take x`. -/
def svIt (M : Mat) (ρ : Valn) (r L : Nat) (τ : Valn) (k : Nat) : T :=
  shIt (ρ.v r) (succ (ρ.v r)) (t2X1 M r L τ) k

/-- **Residual (seed part, case sv), closed form**: the fields of `SeedRel` for the iterates `σ^k(X₁)`, `k ≥ 1`. -/
def SVClosed (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ X, ρ.o r = psi (ρ.v r) X z → ∀ k, 1 ≤ k →
    svIt M ρ r L τ k < X ∧ isOT (svIt M ρ r L τ k) = true ∧ HiAt (ρ.v r) X ∧ HiAt (ρ.v r) (svIt M ρ r L τ k) ∧
      REr X (svIt M ρ r L τ k) ∧ RelR (ρ.v r) (svIt M ρ r L τ k) X

/-- **`SeedRel` in the case sv from the closed form.** -/
theorem seedRel_sv {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hsv : T2SVCase M r L) (hcl : SVClosed M ρ r L)
    {n : Nat} (hn : 2 ≤ n)
    (hlow : ∀ m, 1 ≤ m → m < n → ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ → Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ)
    {σ : Valn}
    (hCN : Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ)
    (hOT : ∀ b j, r + L ≤ j → j < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n).length → isOT (valB σ b j) = true) :
    SeedRel ρ σ r := by
  obtain ⟨hq, hux⟩ := hsv
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  have J := C.pre (r + L) (by omega) (by omega)
  have hSV : SVRel M ρ r L :=
    ⟨sv_rw_ofV3 C.std C.ne I C hlen hr hq hux (t2SVStrict_holds C.std C.ne I C hlen hr hq hux)⟩
  have hnc : ¬ T2CCase M r L := by
    rintro ⟨q, hq', hqr, _⟩
    rw [hq] at hq'; exact hqr (Option.some.inj hq').symm
  have hdec := seed_dec_notC C hz h2 hlen hr hn hCN hOT hnc
  rw [cvals_eq_mapC hCN] at hdec
  have hval := seed_r_value_svV3 C.std C.ne I C hz h2 hlen hr hq hux hSV J.cons J.rank n hn hlow σ hCN hdec
  obtain ⟨X, hX⟩ := o_psi_sub I.cons hrM
  rw [sf_ot (I.good.ot_v r hrM)] at hX
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hcl _ J.cons X hX (n - 1) (by omega)
  exact ⟨X, _, hX, hval, f1, f2, f3, f4, f5, f6⟩

/-- **Residual (seed part)**: the closed form `SVClosed` in the case sv; outside it `SeedRel` at `r` in every
`M[n]`, and the decrease of the counted children of `r` in the case C. -/
def T2BelowSeedAtF (M : Mat) (ρ : Valn) : Prop :=
  (∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → T2SVCase M r L → SVClosed M ρ r L) ∧
  (∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ¬ T2SVCase M r L → ∀ n, 2 ≤ n →
    (∀ m, 1 ≤ m → m < n → ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ → Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ) →
    ∀ σ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ →
    (∀ b j, r + L ≤ j → j < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n).length → isOT (valB σ b j) = true) →
    σ.v r = ρ.v r →
    SeedRel ρ σ r ∧ (T2CCase M r L → (cvals (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n) σ r).Pairwise (fun a b => b ≤ a)))

theorem t2BelowSeedAtE_of_F {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (h : T2BelowSeedAtF M ρ) : T2BelowSeedAtE M ρ := by
  intro r L hlen hr n hn hlow σ hCN hOT hvr
  by_cases hsv : T2SVCase M r L
  · refine ⟨seedRel_sv C hz h2 hlen hr hsv (h.1 r L hlen hr hsv) hn hlow hCN hOT, fun hc => ?_⟩
    obtain ⟨q, hq', hqr, _⟩ := hc
    rw [hsv.1] at hq'; exact absurd (Option.some.inj hq').symm hqr
  · exact h.2 r L hlen hr hsv n hn hlow σ hCN hOT hvr

/-- **The input `hBXU2` of `translation_order_res30`** from the seed part (closed form in the case sv) and the
absorption part. -/
theorem t2Below_of_seedF_absW (hS : T2AtV3 (fun M ρ => T2BelowSeedAtF M ρ))
    (hA : T2AtV3 (fun M ρ => T2BelowAbsAtW M ρ)) : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ) :=
  t2Below_of_seedE_absW (fun M ρ rk C hz h2 => t2BelowSeedAtE_of_F C hz h2 (hS M ρ rk C hz h2)) hA

end Ytosk.ABlw

#print axioms Ytosk.ABlw.seedRel_sv
#print axioms Ytosk.ABlw.t2Below_of_seedF_absW
