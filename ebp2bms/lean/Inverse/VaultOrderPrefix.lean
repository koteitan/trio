import Inverse.VaultSeedReduction
import Ytosk.V3ASibCopy1

/-! # Subscripts increase with prefix length under regularity -/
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

def Regular := ∀ M, standard M → Good3 M (valuation M)
variable (good : Regular)

include good in
theorem take_sub (hs : standard M) (hi : i < p) (hl : p ≤ M.length) :
    (valuation (M.take p)).v i ≤ (valuation M).v i := by
  induction M using List.reverseRecOn with
  | nil => simp at hl;omega
  | append_singleton M x ih =>
    by_cases he : p = (M ++ [x]).length
    · rw [he,List.take_length]
    have ht : (M ++ [x]).take M.length = M := by simp
    have hm := Sibling.take (i:=M.length) hs
    rw [ht] at hm
    simp at hl he
    have hp : p ≤ M.length := by omega
    have hx := (Truncation.erase hs (p:=M.length) (by simp) (good _ hs)
      (good _ (Sibling.take hs)).ot_o).2 i (hi.trans_le hp)
    rw [ht] at hx
    rw [List.take_append_of_le_length hp]
    exact (ih hm hp).trans hx.2

#print axioms take_sub
end Ytosk.Inverse.OrderProof

