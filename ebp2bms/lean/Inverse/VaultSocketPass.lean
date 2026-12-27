import Inverse.VaultSocketPath

/-! # The edited valuation solves every prefix equation -/
namespace Ytosk.Inverse.Socket
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

namespace Path
variable {a b c s u v t w : T} {π : Nat → Bool}

variable (h₀ : ρ.o 0 = psi z b z) (hx : isOT x = true) (hl : x < Om one)
  (hz : z < x) (hs : s ≤ x) (hot : isOT (psi z (fs b x) z) = true)
include h₀ hx hl hz hs hot

theorem moving (hi : π i = true) (h : move M π ρ i s = true) :
    (edit π ρ b x).o i = oRhs M (edit π ρ b x) i := by
  unfold move at h
  split at h
  · rename_i a t j L he hk
    have hk' : children M i = L.reverse ++ [j] := by
      simpa using congrArg List.reverse hk
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨ha,h⟩,hj⟩ := h
    by_cases hi' : i = 0
    · subst i
      rw [h₀] at he
      cases he
      exact (linked hk' hj ha hx hl hz hs hot).symm
    obtain ⟨⟨ho,ha'⟩,hc⟩ := h.resolve_left hi'
    have hn : t ≠ z := by intro hh;subst t;contradiction
    have he' := fs_psi_pass hn hc ha' x
    have ht := (fs_ot_lt ho (valid_fs (cof_psi_pass hn hc ha') hx hl)).1
    rw [he'] at ht
    rw [linked hk' hj ha hx hl hz hs ht]
    simp [edit,hi',hi,he,he']
  contradiction

theorem equations (hc : Cons M ρ) (hp : p ≤ M.length) (hr : π 0 = true)
    (h : (List.range p).all (check M π ρ s) = true) :
    Partial M p (edit π ρ b x) := by
  intro i hi
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  obtain ⟨hv,ho⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨hc₁,hc₂⟩ := hc i (hi.trans_le hp)
  refine ⟨?_,hc₂.trans (same_v hv).symm⟩
  split at ho
  · exact moving h₀ hx hl hz hs hot (by assumption) ho
  · rename_i hn
    have hi' : 0 < i := Nat.pos_of_ne_zero (by rintro rfl;exact hn hr)
    rw [still hi' (Bool.eq_false_iff.mpr hn),hc₁]
    unfold oRhs
    rw [same_cnt ho (fun _ h => h)]
    rfl

#print axioms equations
end Path
end Ytosk.Inverse.Socket

