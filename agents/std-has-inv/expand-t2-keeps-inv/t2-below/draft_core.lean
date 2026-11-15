/-
**t2-below, the seed part: the fields of `SeedRel` that follow from the others (2026-11-16).**

- `HiAt V X` follows from `X′ < X`, `HiAt V X′` and `REr X X′` (`hiAt_of_rer`): the last summand of `X` is above the
  tail of `X′`.  `SeedRelN` is `SeedRel` without this field.
- In the case sv the iterates `σ^k(X₁)` are standard (`isOT_shIt`) and their summands are at least `Ω_{V+2}`
  (`T2SeedSVFix.hi` for `X₁`, proved in the step context by `t2SeedSVFix_holdsV3`, and `allGe_sh`).  `SVCore` keeps
  only `σ^k(X₁) < X`, `REr X (σ^k(X₁))` and `RelR V (σ^k(X₁)) X`.
`T2BelowSeedAtG` is the seed residual in this form; `t2Below_of_seedG_absW` is the entry.
-/
import Ytosk.V3ABlwSV

namespace Ytosk.ABlw
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The summands of `X` are high when those of `X′ < X` are and `X`, `X′` differ only at the right end. -/
theorem hiAt_of_rer {V X X' : T} (hlt : X' < X) (hhi' : HiAt V X') (hre : REr X X') : HiAt V X := by
  obtain ⟨P, a, x, T', rfl, rfl, hT⟩ := hre
  intro q hq
  rw [summands_app] at hq
  rcases List.mem_append.mp hq with h | h
  · exact hhi' q (by rw [summands_app]; exact List.mem_append_left _ h)
  · have hq' : q = psi a x z := by simpa [summands] using h
    subst hq'
    have hT'lt : T' < psi a x z := (app_lt_app_left_iff P).mp hlt
    cases T' with
    | z => exact absurd rfl hT
    | psi a1 b1 c1 =>
      have h1 : ¬ psi a1 b1 z < psi (succ V) z z :=
        hhi' _ (by rw [summands_app]; exact List.mem_append_right _ (by simp [summands]))
      have h2 : psi a1 b1 z ≤ psi a1 b1 c1 := head_le_self (psi a1 b1 c1)
      intro hc
      exact h1 (lt_of_le_of_lt h2 (lt_trans hT'lt hc))

/-- `SeedRel` without the field `HiAt V X`. -/
def SeedRelN (ρ σ : Valn) (r : Nat) : Prop :=
  ∃ X X', ρ.o r = psi (ρ.v r) X z ∧ σ.o r = psi (ρ.v r) X' z ∧ X' < X ∧ isOT X' = true ∧
    HiAt (ρ.v r) X' ∧ REr X X' ∧ RelR (ρ.v r) X' X

theorem seedRel_of_N {ρ σ : Valn} {r : Nat} (h : SeedRelN ρ σ r) : SeedRel ρ σ r := by
  obtain ⟨X, X', hX, hX', hlt, hot, hhi', hre, hR⟩ := h
  exact ⟨X, X', hX, hX', hlt, hot, hiAt_of_rer hlt hhi' hre, hhi', hre, hR⟩

/-- **Residual (seed part, case sv), the core of the closed form**: for the iterates `σ^k(X₁)`, `k ≥ 1`. -/
def SVCore (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ X, ρ.o r = psi (ρ.v r) X z → ∀ k, 1 ≤ k →
    svIt M ρ r L τ k < X ∧ REr X (svIt M ρ r L τ k) ∧ RelR (ρ.v r) (svIt M ρ r L τ k) X

theorem svClosed_of_core {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hsv : T2SVCase M r L) (h : SVCore M ρ r L) : SVClosed M ρ r L := by
  obtain ⟨hq, hux⟩ := hsv
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  have hVot : isOT (ρ.v r) = true := I.good.ot_v r hrM
  have hV'ot : isOT (succ (ρ.v r)) = true := isOT_succ hVot
  have hVV : ρ.v r < succ (ρ.v r) := lt_succ_self _
  intro τ hτ X hX k hk
  obtain ⟨hG, hvr, _⟩ := sv_children_ctxV3 C.std C.ne I C hlen hr hq hux hτ
  have hrT : r < (M.take (r + L)).length := by rw [List.length_take]; omega
  have hX1 : isOT (t2X1 M r L τ) = true := by
    have h1 := hG.ot_o r hrT
    rw [o_cl_eq hτ hG hrT] at h1
    exact isOT_arg h1
  have hFix := t2SeedSVFix_holdsV3 C.std C.ne I C hlen hr hq hux
  have hweak : ∀ R, AllGeT (psi (succ (succ (ρ.v r))) z z) R → AllGeT (psi (succ (ρ.v r)) z z) R :=
    fun R hR q hq hlt =>
      hR q hq (lt_trans hlt (psi_lt_psi_z_iff.mpr (Or.inl (lt_succ_self (succ (ρ.v r))))))
  have hall : ∀ j, AllGeT (psi (succ (succ (ρ.v r))) z z) (shIt (ρ.v r) (succ (ρ.v r)) (t2X1 M r L τ) j) := by
    intro j
    induction j with
    | zero => exact hFix.hi τ hτ
    | succ j ih =>
      exact G.allGe_sh hVot hV'ot hVV (isOT_shIt hVot hV'ot hVV hX1 j) (hweak _ ih)
  obtain ⟨f1, f5, f6⟩ := h τ hτ X hX k hk
  have hhi' : HiAt (ρ.v r) (svIt M ρ r L τ k) := hweak _ (hall k)
  exact ⟨f1, isOT_shIt hVot hV'ot hVV hX1 k, hiAt_of_rer f1 hhi' f5, hhi', f5, f6⟩

/-- **Residual (seed part)**: `SVCore` in the case sv; outside it `SeedRelN` at `r` in every `M[n]`, and the decrease
of the counted children of `r` in the case C. -/
def T2BelowSeedAtG (M : Mat) (ρ : Valn) : Prop :=
  (∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → T2SVCase M r L → SVCore M ρ r L) ∧
  (∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ¬ T2SVCase M r L → ∀ n, 2 ≤ n →
    (∀ m, 1 ≤ m → m < n → ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ → Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ) →
    ∀ σ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ →
    (∀ b j, r + L ≤ j → j < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n).length → isOT (valB σ b j) = true) →
    σ.v r = ρ.v r →
    SeedRelN ρ σ r ∧ (T2CCase M r L → (cvals (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n) σ r).Pairwise (fun a b => b ≤ a)))

theorem t2BelowSeedAtF_of_G {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (h : T2BelowSeedAtG M ρ) : T2BelowSeedAtF M ρ := by
  refine ⟨fun r L hlen hr hsv => svClosed_of_core C hlen hr hsv (h.1 r L hlen hr hsv),
    fun r L hlen hr hsv n hn hlow σ hCN hOT hvr => ?_⟩
  obtain ⟨hRel, hdec⟩ := h.2 r L hlen hr hsv n hn hlow σ hCN hOT hvr
  exact ⟨seedRel_of_N hRel, hdec⟩

/-- **The input `hBXU2` of `translation_order_res30`** from the seed part (`SVCore` in the case sv, `SeedRelN`
outside it, the decrease of the counted children of `r` in the case C) and the absorption part. -/
theorem t2Below_of_seedG_absW (hS : T2AtV3 (fun M ρ => T2BelowSeedAtG M ρ))
    (hA : T2AtV3 (fun M ρ => T2BelowAbsAtW M ρ)) : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ) :=
  t2Below_of_seedF_absW (fun M ρ rk C hz h2 => t2BelowSeedAtF_of_G C (hS M ρ rk C hz h2)) hA

end Ytosk.ABlw

#print axioms Ytosk.ABlw.svClosed_of_core
#print axioms Ytosk.ABlw.t2Below_of_seedG_absW
