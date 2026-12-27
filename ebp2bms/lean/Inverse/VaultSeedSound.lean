import Inverse.VaultSeedInterval

/-! # No evaluation of the repeated part is needed in the certificate -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
variable (h : Case M r L) (hp : par M 0 (r+L) = some q) (hne : q ≠ r)
  (hg : Good3 M (valuation M)) (hn : 2 ≤ n)
include h hp hne



def Seed (M : Mat) (r L q : Nat) :=
  Route ((valuation M).v r) (exponent M r L q) (input M r) (start M r q)

theorem seed_bounds (good : ∀ P, standard P → Good3 P (valuation P))
    (hnc : ¬ Counted M r q) (hd : Seed M r L q) (k : Nat) :
    fsD ((valuation M).o r) (natT k) < (valuation (expand M (k+2))).o r ∧
      (valuation (expand M (k+2))).o r < (valuation M).o r := by
  have hg := good M h.std
  have gn (n : Nat) := good _ (h.standard_step (n+2))
  have hr := (Local.source h).size
  have hv := hg.ot_v _ hr
  have hc := consistent h.std.1 h.std.2
  obtain ⟨hX,hJ⟩ := sInvXJ_std h.std.1 h.std.2
  obtain ⟨_,hrk⟩ := rk_std h.std.1 h.std.2
  obtain ⟨hq,hb,_⟩ := h.indirect hp hne
  have he : isOT (exponent M r L q) = true := by
    apply isOT_sumN
    intro t ht
    simp only [List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨d,_,rfl⟩
    · rfl
    exact isOT_bumpTerm hg _ _
  have hl := qn_omega_lev hX hJ hc hg hrk (by have := h.len;omega) h.par hp hq hb
  unfold Seed at hd
  have hnz : start M r q ≠ z := by generalize input M r = x, start M r q = b at hd ⊢;cases hd <;> simp
  obtain ⟨hbo,hu⟩ := pair h hp hne hg hnc (good _ (h.standard_step 1))
    (good _ (Sibling.take (h.standard_step 2))) (gn 0) hnz
  obtain ⟨_,hy,hby,_⟩ := argument h hp hne hg (le_refl 2) (gn 0)
  obtain ⟨h₁,h₂⟩ := hd.interval hv he hl hbo hy hby.le hu k
  have ho : (valuation M).o r = psi ((valuation M).v r) (input M r) z := o_cl_eq hc hg hr
  rw [ho,orbit h hp hne hg gn k,fsD_psi hd.shape.1 hd.shape.2]
  exact ⟨psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h₁⟩),psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h₂⟩)⟩

#print axioms seed_bounds

end Indirect
end Ytosk.Inverse.ThirdRow

