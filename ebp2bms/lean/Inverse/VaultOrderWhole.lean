import Inverse.VaultOrderSmall

/-! # From the high adjacent pairs to the full sibling order -/
namespace Ytosk.Inverse.OrderProof
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

variable (good : Regular)

include good

theorem whole (hs : standard M) (ht : Twins M (valuation M)) : SibColW M (valuation M) := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  apply sibColW_of_U X (consistent hs.1 hs.2) (good _ hs)
  intro p i j hi hj hij hnext he hb hn
  have h₂ := e2_ne_zero_of_not_counted he hb hn
  have h₁ := J j p h₂ (mem_children_iff.mp hj).2
  have he' : entry M 2 j = 1 := by have := X.z2 j;omega
  apply ht p i j hi hj hij hnext he _ he'
  refine lt_of_le_of_ne h₁ ?_
  intro h
  apply hb
  rw [he,col_eq_entries,bump,X.r0p _ _ (mem_children_iff.mp hj).2,h,he']

theorem shorten (hs : standard M) (ht : Twins M (valuation M)) (p : Nat) :
    Twins (M.take p) (valuation (M.take p)) := by
  induction M using List.reverseRecOn with
  | nil => simp;exact ht
  | append_singleton M x ih =>
    by_cases hl : (M ++ [x]).length ≤ p
    · rwa [List.take_of_length_le hl]
    have he : (M ++ [x]).take M.length = M := by simp
    have hm := Sibling.take (i:=M.length) hs
    rw [he] at hm
    rw [List.take_append_of_le_length (by simp at hl;omega)]
    apply ih hm
    intro m i j hi hj hij hnext heq h₁ h₂
    have hj' := (mem_children hj).2
    apply earlier good hs hm (by simp) (by simp) ht ⟨hi,hj,hij,hnext,heq,h₁,h₂⟩ hj'
    have hh := take_sub good hs hj' (by simp)
    rwa [he] at hh

#print axioms whole
#print axioms shorten
end Ytosk.Inverse.OrderProof

