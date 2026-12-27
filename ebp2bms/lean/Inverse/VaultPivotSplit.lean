import Inverse.VaultPivotSeed
import Ytosk.V3TP1

/-! # Split stability through an arbitrary interior diagonal point -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Trace
variable {a b c s t u v w μ : T} {π : Nat → Bool}


theorem mono (ht : HoleT μ b μ t) (hs : s ≤ x) : fsD t s ≤ fsD t x := by
  rcases hs.eq_or_lt with rfl|h
  · exact le_rfl
  rcases ht with h₁|⟨a,_,h₂⟩
  · exact (fsD_mono_big h₁ h).le
  exact (h₂.fsD_mono h).le

theorem high {t : T} (hb₀ : cof u = .big μ) (hc : HoleT μ u μ t) (hs : ∃ a v, s = psi a v z)
    (hx₀ : ∃ a v, x = psi a v z)
    (h : (split (fsD t s) w).2 = z) (hx : s ≤ x) : (split (fsD t x) w).2 = z := by
  induction t with
  | z => exact (holeT_ne_z hc rfl).elim
  | psi a b c _ _ ih =>
    cases c with
    | psi d e f =>
      change (split (psi a b (fsD (psi d e f) s)) w).2 = z at h
      change (split (psi a b (fsD (psi d e f) x)) w).2 = z
      rw [split] at h ⊢
      split at h
      · contradiction
      · rename_i hn;rw [if_neg hn];exact ih (holeT_rest (by simp) hc) h
    | z =>
      have he (η : T) (hη : ∃ a v, η = psi a v z) : ∃ r q, fsD (psi a b z) η = psi r q z := by
        by_cases hb : b = z
        · subst b
          have ha : a ≠ z := by
            intro h₁;subst a
            have := holeT_not_succ hc
            contradiction
          by_cases hu : isSucc a = true
          · rw [fsD,if_pos rfl,if_neg ha,if_pos hu]
            exact hη
          rw [fsD_sub ha (Bool.eq_false_iff.mpr hu)]
          exact ⟨_,_,rfl⟩
        rw [fsD_psi hb (holeT_not_succ (holeT_arg hb hc hb₀))]
        exact ⟨_,_,rfl⟩
      have hh := mono hc hx
      obtain ⟨l,m,h₁⟩ := he s hs
      obtain ⟨r,q,h₂⟩ := he x hx₀
      rw [h₁,h₂] at hh
      rw [h₁,split] at h
      rw [h₂,split]
      split at h
      · contradiction
      · rename_i hn
        rw [if_neg (show ¬ lt (psi r q z) w = true from fun ht => hn (hh.trans_lt ht))]
        rfl


#print axioms high
end Trace
end Ytosk.Inverse.Pivot

