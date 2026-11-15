/-
**t2-below, the seed part, case sv: the core from one equation (2026-11-16).**

`SVFs`: every iterate `σ^k(X₁)` (`k ≥ 1`) of the shift on the argument of `o(r)` in `M.take x` is a member of the
fundamental sequence of the argument `X` of `o_M(r)`: `σ^k(X₁) = fs X j` for a natural index `j` in range
(`ValidLt X j`), and `σ^k(X₁)` is not `X` without its last summand.  Then `σ^k(X₁) < X` (`fs_lt`), `σ^k(X₁) ◁ X`
(`lhd_fs`, `lhd_natT_z`), hence `RelR V (σ^k X₁) X`, and `REr X (σ^k X₁)` because `fs` acts on the last summand
(`fs_app`).  So `SVFs` gives `SVCore`.
`T2BelowSeedAtH` is the seed residual with `SVFs` in the case sv; `t2Below_of_seedH_absW` is the entry.
-/
import Ytosk.V3ABlwCore

namespace Ytosk.ABlw
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- `◁` at the index `0` gives `RelR` at every `q`. -/
theorem relR_of_lhd {q b A : T} (h : Lhd z b A) : RelR q b A := by
  intro u _ c hc1 hc2 g hg
  obtain ⟨y, hy, hgy⟩ := h.2 u c hc1 hc2 g hg
  rcases List.mem_append.mp hy with hy | hy
  · exact Or.inr ⟨y, List.mem_append_left _ (List.mem_cons_of_mem _ hy), hgy⟩
  · have hyz : y = z := by simpa [Gc, comps] using hy
    subst hyz
    exact Or.inr ⟨z, List.mem_append_left _ (List.mem_cons_self ..), hgy⟩

/-- **A member of the fundamental sequence at a natural index** is below, differs only at the right end, and is
related by `RelR`. -/
theorem core_of_fs {V X : T} {j : Nat} (hXot : isOT X = true) (hV : ValidLt X (natT j))
    (hne : fs X (natT j) ≠ init X) :
    fs X (natT j) < X ∧ REr X (fs X (natT j)) ∧ RelR V (fs X (natT j)) X := by
  have hXz : X ≠ z := by
    intro h0; rw [h0] at hV; simp [ValidLt, cof] at hV
  refine ⟨fs_lt hV, ?_, relR_of_lhd (lhd_natT_z (lhd_fs hXot hV))⟩
  obtain ⟨a, b, hlast⟩ := last_psi_form hXz
  have hX' : X = app (init X) (psi a b z) := by rw [← hlast]; exact (init_app_last X).symm
  have hne' : psi a b z ≠ z := by simp
  have hfs : fs X (natT j) = app (init X) (fs (psi a b z) (natT j)) := by
    calc fs X (natT j) = fs (app (init X) (psi a b z)) (natT j) := by rw [← hX']
      _ = app (init X) (fs (psi a b z) (natT j)) := fs_app (init X) hne' (natT j)
  exact ⟨init X, a, b, fs (psi a b z) (natT j), hX', hfs, fun h0 => hne (by rw [hfs, h0, app_z_right])⟩

/-- **Residual (seed part, case sv), one equation**: the iterates of the shift are members of the fundamental
sequence of the argument `X` of `o_M(r)`, at a natural index in range, and they are not `X` without its last
summand. -/
def SVFs (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ X, ρ.o r = psi (ρ.v r) X z → ∀ k, 1 ≤ k →
    ∃ j, ValidLt X (natT j) ∧ svIt M ρ r L τ k = fs X (natT j) ∧ svIt M ρ r L τ k ≠ init X

theorem svCore_of_fs {M : Mat} {ρ : Valn} {r L : Nat} (hoM : isOT (ρ.o r) = true) (h : SVFs M ρ r L) :
    SVCore M ρ r L := by
  intro τ hτ X hX k hk
  obtain ⟨j, hV, heq, hne⟩ := h τ hτ X hX k hk
  rw [hX] at hoM
  rw [heq] at hne ⊢
  exact core_of_fs (isOT_arg hoM) hV hne

/-- **Residual (seed part)**: `SVFs` in the case sv; outside it `SeedRelN` at `r` in every `M[n]`, and the decrease
of the counted children of `r` in the case C. -/
def T2BelowSeedAtH (M : Mat) (ρ : Valn) : Prop :=
  (∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → T2SVCase M r L → SVFs M ρ r L) ∧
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

theorem t2BelowSeedAtG_of_H {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (h : T2BelowSeedAtH M ρ) : T2BelowSeedAtG M ρ := by
  refine ⟨fun r L hlen hr hsv => ?_, h.2⟩
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  exact svCore_of_fs (C.I.good.ot_o r hrM) (h.1 r L hlen hr hsv)

/-- **The input `hBXU2` of `translation_order_res30`** from the seed part (`SVFs` in the case sv, `SeedRelN` outside
it, the decrease of the counted children of `r` in the case C) and the absorption part. -/
theorem t2Below_of_seedH_absW (hS : T2AtV3 (fun M ρ => T2BelowSeedAtH M ρ))
    (hA : T2AtV3 (fun M ρ => T2BelowAbsAtW M ρ)) : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ) :=
  t2Below_of_seedG_absW (fun M ρ rk C hz h2 => t2BelowSeedAtG_of_H C (hS M ρ rk C hz h2)) hA

end Ytosk.ABlw

#print axioms Ytosk.ABlw.core_of_fs
#print axioms Ytosk.ABlw.t2Below_of_seedH_absW
