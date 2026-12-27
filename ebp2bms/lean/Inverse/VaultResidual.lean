import Inverse.VaultNested
import Inverse.BandCases

/-! # Removing the images of the index translation and repeated omega blocks -/
namespace Ytosk.Inverse.Vault.Replay
open T Forest Graft Levels
open Principal (standard)
open Markers (A)
open Stack (Tree Roots)
variable {P M N : Mat} {k i : Nat} {x y b : T}

open BMRank (rank Correct)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {D E : trio.State} {a : exbOT.State}
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000


namespace Peak
open Index.OmegaTower (runs runs_next cell_len second_bounds)
open Index.Extension (convert? convert_iff Domain output domain_bounds)

def fromIndex (M : Mat) := decide (convert? (writeTerm (evaluate M)) = some M)

theorem fromIndex_iff :
    fromIndex M = true ↔ ∃ a, ∃ h : Domain a, (output a h).1 = M := by
  rw [fromIndex,decide_eq_true_eq,convert_iff]
  constructor
  · rintro ⟨a,h,_,he⟩
    exact ⟨a,h,he.symm⟩
  rintro ⟨a,h,rfl⟩
  exact ⟨a,h,by rw [Index.OmegaTower.hit_eval (Index.Extension.search h),write_read],rfl⟩

theorem runs_length (d r n j : Nat) : (runs d r n j).length = (n+3)*j := by
  induction j generalizing d r with
  | zero => simp [runs]
  | succ j ih =>
    rw [runs_next,List.length_append,cell_len,ih,Nat.mul_succ,Nat.add_comm]

def repeated (M : Mat) := (List.range M.length).any fun n =>
  decide (M = runs 0 0 (n+1) (M.length/(n+4)-1+1))

theorem repeated_iff : repeated M = true ↔ ∃ n j, M = runs 0 0 (n+1) (j+1) := by
  simp only [repeated,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨n,_,he⟩;exact ⟨n,_,he⟩
  rintro ⟨n,j,rfl⟩
  refine ⟨n,?_,?_⟩
  · rw [runs_next,List.length_append,cell_len];omega
  rw [runs_length,Nat.mul_div_cancel_left _ (by omega : 0 < n+4),Nat.add_sub_cancel]

def residual (M : Mat) : Bool := target M && !fromIndex M && !repeated M && guarded M

theorem unresolved (hc : Candidate k D) (hd : Inside k D.1) (ih : Earlier D) :
    residual D.1 = true ∨ Correct D := by
  have ha := hc.regular.atomic
  have finish (h : Remaining.At D.1) : Correct D := by
    apply BMRank.of_tree
    apply Forest.certify ih ha _ h
    rw [← Weak.atomic_root ha D.2.1 D.2.2]
    exact h.1
  cases hf : fromIndex D.1 with
  | true =>
    obtain ⟨a,h,he⟩ := fromIndex_iff.mp hf
    apply Or.inr
    apply finish
    rw [← he]
    exact domain_bounds h (he ▸ ha.1)
  | false =>
    cases hr : repeated D.1 with
    | true =>
      obtain ⟨n,j,he⟩ := repeated_iff.mp hr
      exact .inr (finish (he.symm ▸ second_bounds n j))
    | false =>
      rcases guarded_or_done ha ih with hg|hg
      · rcases tail_or_done hc hd ih with ht|ht
        · left
          have hl := length_bound hc
          have hh : target D.1 = true := by
            simp only [target,Bool.and_eq_true,List.any_eq_true,List.mem_range]
            exact ⟨eligible_of hc hd,k,by omega,level_of hc hd,ht⟩
          simp [residual,hf,hr,hg,hh]
        exact .inr ht
      exact .inr hg

theorem complete_iff_residual :
    Complete ↔ ∀ M, residual M = true → ∀ n, ∃ j, witness M n j = true := by
  constructor
  · intro h M hm
    simp only [residual,Bool.and_eq_true] at hm
    exact full_iff.mp h _ hm.1.1.1
  intro h
  apply complete_by
  intro k D hd hc ih
  rcases unresolved hc hd ih with hr|hr
  · have hm := witnessed.mp (h _ hr)
    apply BMRank.of_tree
    apply Forest.certify ih hc.regular.atomic _ hm
    rw [← Weak.atomic_root hc.regular.atomic D.2.1 D.2.2]
    exact hm.1
  exact hr

theorem removed : target [(0,0,0),(1,1,1),(2,1,0),(3,1,0)] = true ∧
    residual [(0,0,0),(1,1,1),(2,1,0),(3,1,0)] = false := by
  refine ⟨by decide,?_⟩
  have hh : repeated [(0,0,0),(1,1,1),(2,1,0),(3,1,0)] = true := repeated_iff.mpr ⟨0,0,rfl⟩
  simp [residual,hh]

#print axioms complete_iff_residual
#print axioms fromIndex_iff
#print axioms repeated_iff
end Peak
end Ytosk.Inverse.Vault.Replay

