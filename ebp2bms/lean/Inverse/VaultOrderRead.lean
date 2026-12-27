import Inverse.VaultOrderFirstCopy

/-! # A parent or ancestor upgrade target used inside a prefix keeps its subscript -/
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

include good in
theorem keep (hs : standard M) (hi : i < p) (hl : p ≤ M.length)
    (he : par M 1 i = some g ∨ (upg M i = some g ∧ g ≠ i+1 ∧ i+1 < p)) :
    (valuation M).v g = (valuation (M.take p)).v g := by
  induction M using List.reverseRecOn with
  | nil => simp at hl;omega
  | append_singleton M x ih =>
    by_cases h : p = (M ++ [x]).length
    · rw [h,List.take_length]
    simp at hl h
    have hh : p ≤ M.length := by omega
    have ht : (M ++ [x]).take M.length = M := by simp
    have hx : M.length+1 = (M ++ [x]).length := by simp
    have hs' := Sibling.take (i:=M.length) hs
    obtain ⟨rk,hr⟩ := rk_std hs'.1 hs'.2
    have hv := v_stable_drop hx hs.1 hs.2 (consistent hs.1 hs.2) (good _ hs)
      (consistent hs'.1 hs'.2) hr (hi.trans_le hh)
      (he.imp_right (fun h => ⟨h.1,h.2.1⟩))
    rw [ht] at hv hs'
    rw [List.take_append_of_le_length hh,← hv]
    apply ih hs' hh
    rcases he with h|⟨h,hn⟩
    · left;rw [← ht,par_take _ _ _ (hi.trans_le hh),h]
    right
    refine ⟨?_,hn⟩
    rw [← ht,upg_take _ (hn.2.trans_le hh : i+1 < M.length)]
    exact h

#print axioms keep

end Ytosk.Inverse.OrderProof

