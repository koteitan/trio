import Inverse.StairCopies

/-! # Search through the interior of all the staircase intervals -/
namespace Ytosk.Inverse.Ridge
open T Relation Forest Witness Levels
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {k n : Nat} {t : T} {B : Mat}

def child (k n : Nat) := trio.step (step (k+3)) n

theorem step_mat (n : Nat) : (step n).1 = highM.1 ++ stairs n := stairs_eq highM.1 n

theorem child_fs (k n : Nat) :
    evaluate (child k (n+1)).1 = fs (stairTerm Lift.W k) (natT (n+1)) := by
  change evaluate (expand (step (k+3)).1 _) = _
  rw [step_mat,stair_exact high,stairs_value high (k+1)]; rfl

theorem child_desc (k n : Nat) : evaluate (child k n).1 < evaluate (step (k+3)).1 := by
  change evaluate (expand (step (k+3)).1 _) < _
  rw [step_mat]; exact stair_desc high _ _

theorem child_first (k : Nat) : (child k 1).1 = (step (k+2)).1 := by
  change expand (step (k+3)).1 1 = _
  rw [expand_one,step_mat,step_mat,stairs_succ (k+2),← List.append_assoc]
  rw [List.length_append (bs := [_]),List.length_singleton,Nat.add_sub_cancel,List.take_left]

theorem child_strict (k : Nat) : StrictMono (fun n => evaluate (child k n).1) := by
  apply strictMono_nat_of_lt_succ
  intro i
  dsimp only
  cases i with
  | zero =>
    rw [child_first]
    have he : (child k 0).1 = (step (k+1)).1 := by
      change expand (step (k+3)).1 0 = _
      rw [step_mat,step_mat,stair_expand,show plate k 0 = [] from rfl,List.append_nil]
    rw [he]; exact strict (Nat.lt_succ_self _)
  | succ i =>
    rw [child_fs,child_fs]
    exact stair_mono _ _ (Nat.lt_succ_self _)

theorem enter_step (hl : evaluate (step (k+2)).1 < t)
    (hu : t ≤ evaluate (step (k+3)).1) (hb : Search.Succeeds t B (step (k+3)).1) :
    Search.Succeeds t B SRO := by
  have hu' : t < evaluate summit.1 := hu.trans_lt (desc high _)
  have ht : Woods.ceiling Lift.W ≤ evaluate (step (k+2)).1 :=
    strict.monotone (by omega : 2 ≤ k+2)
  apply navigate (ht.trans hl.le) hu'.le
  apply Search.raise (n := k+3) (fun h => hu'.ne h.2.symm) hu
  intro i hi he
  rcases hi.eq_or_lt with rfl|hi
  · exact hb
  exact (hl.not_ge (he.trans (strict.monotone (by omega : i ≤ k+2)))).elim

theorem child_hit (k n : Nat) :
    ∃ a : exbOT.State, readTerm a.1 = Low.val Lift.W (towerAt k (n+2)) ∧
      Criterion.Hit a (child k (n+2)) := by
  have he : evaluate (child k (n+2)).1 = Low.val Lift.W (towerAt k (n+2)) := by
    rw [child_fs,stair_fs]
  rw [← he]
  apply reached
  · rw [child_fs]
    exact (fs_ot_lt (show isOT (stairTerm Lift.W k) = true from stairs_ot high (k+1))
      ⟨isOT_natT _,by rw [stair_cof];exact ⟨_,rfl⟩⟩).1
  have hh := child_desc k (n+2)
  apply enter_step (k := k) (by
    rw [← child_first]; exact child_strict _ (by omega : 1 < n+2)) hh.le
  apply Search.raise (n := n+2) (fun h => hh.ne h.2.symm) le_rfl
  intro i hi he'
  rcases hi.eq_or_lt with rfl|hi
  · exact ⟨1,by rw [searchFrom,if_pos ⟨(child _ _).2.2,rfl⟩]; rfl⟩
  exact ((child_strict k hi).not_ge he').elim

theorem step_test {a : exbOT.State} (h : Criterion.Hit a (step (k+3))) :
    Criterion.Test a (step (k+3)) := by
  have hv := val_unique h.sound (evaluate_val (step (k+3)).2.1 (step (k+3)).2.2)
  have he : evaluate (step (k+3)).1 = stairTerm Lift.W k := step_eval (k+1)
  intro b hb d
  have hl := (read_lt _ _).mpr hb
  rw [hv,he] at hl
  obtain ⟨m,hm⟩ := fs_cof_omega _ (show isOT (stairTerm Lift.W k) = true from stairs_ot high (k+1))
    (stair_cof _ _) _ ((read_ot _).mpr b.2.1) hl
  obtain ⟨c,hc,hh⟩ := child_hit k (m+d)
  rw [← stair_fs,← child_fs] at hc
  refine ⟨c,_,hh,Term.le_iff_lt_or_eq.mpr (.inl ((read_lt _ _).mp ?_)),(read_lt _ _).mp ?_,
    Criterion.not_lex (BMRank.le (expansion_reach (step (k+3)) (show d ≤ m+d+2 by omega)))⟩
  · rw [hc,child_fs]; exact hm.trans (stair_mono _ _ (by omega : m < m+d+2))
  rw [hc,hv]; exact child_desc _ _

#print axioms child_hit
#print axioms step_test
end Ytosk.Inverse.Ridge
