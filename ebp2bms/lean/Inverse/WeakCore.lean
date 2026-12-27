import Inverse.WeakGraft
import Inverse.FanCut

/-! # The remaining cases for the global inverse -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open BMRank (rank Correct)
variable {A : trio.State}

theorem diag_certified (ha : Atomic P) (hf : Free P) (ht : Certified P) :
    Certified (diag P) := by
  obtain ⟨b,hb⟩ := base ha hf ht
  have hs := Epsilon.diag_std ⟨⟨P,ht.data.1,ht.data.2.1⟩,ha⟩ hf
  have h := advance hb hs.1 hs.2
  unfold Certified
  rw [h.eval]
  exact h

theorem split_diag (ha : Atomic A.1) (hf : Free A.1) (hl : 2 ≤ A.1.length)
    (hz : col A.1 (A.1.length-1) = (1,1,0)) :
    ∃ B : trio.State, trio.Rel B A ∧ Atomic B.1 ∧ Free B.1 ∧ A.1 = diag B.1 := by
  let B := trio.step A 1
  have hn : B.1 = A.1.take (A.1.length-1) := expand_one A.1
  refine ⟨B,⟨ha.1,1,rfl⟩,?_,?_,?_⟩
  · rw [hn]; exact ha.take hl
  · rw [hn]
    intro i hi
    rw [List.length_take] at hi
    rw [col_take _ (by omega : i < A.1.length-1)]
    exact hf i (by omega)
  · have he : A.1[A.1.length-1] = (1,1,0) := by
      simpa [col,List.getD_eq_getElem?_getD,show A.1.length-1 < A.1.length by omega] using hz
    rw [hn,diag,← he,List.take_append_getElem,show A.1.length-1+1 = A.1.length by omega,List.take_length]

def Critical (A : trio.State) := Fixed.Regular A.1 ∧ TRIO.seqlex Fan.summit.1 A.1

theorem all_of_critical (H : ∀ A, Earlier A → Critical A → Certified A.1)
    (A : trio.State) : Certified A.1 := by
  induction A using WellFounded.induction bm4_wf.transGen with
  | h A ih =>
    apply Forest.induction_step ih
    intro ha hl
    by_cases hu : TRIO.seqlex Fan.summit.1 A.1
    · by_cases hf : Free A.1
      · have hn : 2 ≤ A.1.length := by
          by_contra! hc
          have hp := List.length_pos_iff.mpr ha.1
          obtain ⟨c,he⟩ := List.length_eq_one_iff.mp (show A.1.length = 1 by omega)
          have hh := Principal.head A
          rw [he] at hh hl
          change c = (0,0,0) at hh
          rw [hh] at hl
          simp [Tower.peak,TRIO.seqlex,TRIO.collt] at hl
        by_cases hz : col A.1 (A.1.length-1) = (1,1,0)
        · obtain ⟨B,hr,hb,hf',he⟩ := split_diag ha hf hn hz
          rw [he]
          exact diag_certified hb hf' (ih B (.single hr))
        exact H A ih ⟨⟨⟨ha,hf,hn⟩,hz⟩,hu⟩
      obtain ⟨P,N,hf',he,hp,hq⟩ := Epsilon.gap ha hf
      have hd : Certified N.1 := by
        rw [he]
        exact diag_certified P.2 hf' (ih P.1 (BMRank.rank_lt_iff.mp hp))
      exact hd.path N rfl (BMRank.rank_lt_iff.mp hq).to_reflTransGen
    exact Fan.summit_tree.path Fan.summit rfl ((Fan.segment.inside_iff Fan.contains_high A).mpr hu)

theorem certified_of_correct (h : ∀ A, Earlier A → Critical A → Correct A) :
    ∀ A : trio.State, Certified A.1 := by
  apply all_of_critical
  intro A ih hc
  obtain ⟨ho,he⟩ := h A ih hc
  apply BMRank.certified_of_rank ih hc.1.atomic
  · rw [← atomic_root hc.1.atomic A.2.1 A.2.2]; exact ho
  rw [← BMRank.principal,← atomic_root hc.1.atomic A.2.1 A.2.2]
  exact he

theorem complete_iff : Complete ↔ ∀ A, Earlier A → Critical A → Correct A := by
  refine ⟨fun h A _ _ => BMRank.complete_iff.mp h A,fun h => ?_⟩
  apply Forest.complete
  exact certified_of_correct h

theorem bounds_iff : Complete ↔ ∀ A, Earlier A → Critical A → Remaining.At A.1 := by
  refine ⟨fun h A _ hc => ?_,fun h => ?_⟩
  · exact Stack.bounds (certified_of_correct (complete_iff.mp h) A).cut (A := A) .refl hc.1.atomic.1
  apply Forest.complete
  apply all_of_critical
  intro A ih hc
  have hb := h A ih hc
  apply certify ih hc.1.atomic _ hb
  rw [← atomic_root hc.1.atomic A.2.1 A.2.2]
  exact hb.1

#print axioms diag_certified
#print axioms all_of_critical
#print axioms complete_iff
#print axioms bounds_iff
end Ytosk.Inverse.Weak
