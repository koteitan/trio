import Inverse.VaultOrderThirdCopy
import Ytosk.V3ExpT2D

/-! # Retaining a counted child fixes the subscript and earlier outputs -/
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
theorem align (hs : standard M) (hi : i < p) (hl : p ≤ M.length)
    {A C : List Nat} (he : CL (M.take p) i = A ++ j :: C) :
    ∃ R, CL M i = A ++ j :: R ∧ (valuation M).v i = (valuation (M.take p)).v i ∧
      A.map (valuation M).o = A.map (valuation (M.take p)).o := by
  induction M using List.reverseRecOn with
  | nil => simp at hl;omega
  | append_singleton M x ih =>
    by_cases h : p = (M ++ [x]).length
    · rw [h,List.take_length] at he ⊢;exact ⟨C,he,rfl,rfl⟩
    simp at hl h
    have hh : p ≤ M.length := by omega
    have ht : (M ++ [x]).take M.length = M := by simp
    have hx : M.length+1 = (M ++ [x]).length := by simp
    have hs' := Sibling.take (i:=M.length) hs
    have H : Data (M ++ [x]) M.length := ⟨hs,hx,good _ hs'⟩
    rw [ht] at hs'
    rw [List.take_append_of_le_length hh] at he ⊢
    obtain ⟨R,hR,hv,ho⟩ := ih hs' hh he
    have I := H.inv
    obtain ⟨K,hK⟩ := cl_prefix hx I.r0p I.z2 I.sibDec I.z1c I.uat (hi.trans_le hh)
    rw [ht,hR,List.append_assoc,List.cons_append] at hK
    obtain ⟨hv',ho',_⟩ := Extension.Walk.same H hK (by simp [ht,hR])
    rw [ht] at hv' ho'
    exact ⟨_,hK,hv'.symm.trans hv,ho'.symm.trans ho⟩

open ThirdRow
structure Scene (M N : Mat) (r L q n : Nat) : Prop where
  source : ThirdRow.Case M r L
  parent : par M 0 (r+L) = some q
  reps : 2 ≤ n
  dest : N = expand M n

namespace Scene
variable (H : Scene M N r L q n)
include H

theorem std : standard N := H.dest.symm ▸ H.source.standard_step n

theorem common : N.take (r+L) = M.take (r+L) := by
  rw [H.dest,H.source.gexp]
  exact gexp_take_x H.source.len (by have := H.reps;omega)

theorem size : r+L < N.length := by rw [H.dest];exact (H.source.cut H.reps).size

theorem row (hi : i < r+L) (k : Nat) : entry N k i = entry M k i := by
  rw [← entry_take N k hi,H.common,entry_take M k hi]

theorem kids (hi : i < r+L) : children N i = children M i := by
  obtain ⟨_,_,_,_,ha,hb⟩ := H.source.delta
  rw [H.dest,H.source.step ha hb]
  exact children_N2g H.source.len H.source.pos H.source.anc H.parent ha H.reps hi

theorem subUp (hi : i < r+L) (hu : upg N i = some j) : j < r+L ∧ upg M i = some j := by
  obtain ⟨_,_,_,_,ha,hb⟩ := H.source.delta
  rw [H.dest,H.source.step ha hb] at hu
  exact upg_N2g H.source.len H.source.pos H.source.anc H.parent ha H.reps H.source.heights.1 hi hu

end Scene
#print axioms align

end Ytosk.Inverse.OrderProof

