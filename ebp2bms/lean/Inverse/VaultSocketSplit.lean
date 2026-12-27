import Inverse.VaultSocketSeed

/-! # The split in a normalization step can be checked at the seed -/
namespace Ytosk.Inverse.Socket
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

namespace Path
variable {a b c s u v t w : T} {π : Nat → Bool}

def solid : T → Bool
  | z => false
  | psi a b z => decide (b ≠ z) || !(isSucc a)
  | psi _ _ (psi a b c) => solid (psi a b c)

theorem high {t : T} (hc : cof t = .big z) (hs : solid t = true)
    (h : (split (fs t s) w).2 = z) (hx : s ≤ x) : (split (fs t x) w).2 = z := by
  induction t with
  | z => contradiction
  | psi a b c _ _ ih =>
    cases c with
    | psi d e f =>
      change (split (psi a b (fs (psi d e f) s)) w).2 = z at h
      change (split (psi a b (fs (psi d e f) x)) w).2 = z
      rw [split] at h ⊢
      split at h
      · contradiction
      · rename_i hn;rw [if_neg hn];exact ih hc hs h
    | z =>
      have he (η : T) : ∃ r q, fs (psi a b z) η = psi r q z := by
        by_cases hb : b = z
        · subst b
          have ha : a ≠ z := by rintro rfl;contradiction
          simp [solid] at hs
          rw [fs,if_pos rfl,if_neg ha,if_neg (by simp [hs])]
          exact ⟨_,_,rfl⟩
        obtain ⟨h₁,h₂⟩ := cof_psi_inv hb hc
        rw [fs_psi_pass hb h₁ h₂]
        exact ⟨_,_,rfl⟩
      have hh := fs_le_of_le hc hx
      obtain ⟨l,m,h₁⟩ := he s
      obtain ⟨r,q,h₂⟩ := he x
      rw [h₁,h₂] at hh
      rw [h₁,split] at h
      rw [h₂,split]
      split at h
      · contradiction
      · rename_i hn
        rw [if_neg (show ¬ lt (psi r q z) w = true from fun ht => hn (hh.trans_lt ht))]
        rfl

theorem low (hc : cof t = .big z) (hl : (split t w).2 ≠ z) (hx : z < x) :
    fs (split t w).2 x ≠ z := by
  have hh := cof_app (split t w).1 hl
  rw [split_app w t,hc] at hh
  exact ((z_le _).trans_lt (fs_mono hh.symm hx)).ne'

#print axioms high
#print axioms low
end Path
end Ytosk.Inverse.Socket

