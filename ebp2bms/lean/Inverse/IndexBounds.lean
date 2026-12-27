import Inverse.IndexRow

/-! # Local descent and cofinality on the full positive domain of exbToTrio -/
namespace Ytosk.Inverse.Index
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b s : T} {α β γ : Term}
open Googology.Goals Relation
open TrioCofPsi (psiOmega)
variable (X : exbE0.State)
open TrioSucc (auState sX sR sI sZ ladder towerT towerMatrix)
open Locate
variable (Y : exbE0.State)

theorem row_trace (he : X.1 = Y.1.addT Term.t1) (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = false)
    (n : Nat) : Trace 0 (expand (matrix X) n) := by
  obtain ⟨x,hl,hr⟩ := row_roots X Y he hn hz
  refine through_steps X (by rw [he];exact TrioSucc.addT_one_ne_nil _) hr ?_ ?_
    (fun i => (mid_lt hl i).2.trans (mid_lt hl (i+1)).1)
    (fun i => (mid_lt hl i).2.trans (term_upper X Y he _)) n
  · rw [expand_one];exact (line X).take _
  intro i
  rw [shape_row X Y he hn hz (i+1),shape_row X Y he hn hz i,rail_append,← List.append_assoc]
  exact ⟨_,rfl⟩

theorem sandwich (he : X.1 = Y.1.addT Term.t1) (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = false)
    (n : Nat) :
    readTerm (exbOT.step (trioSource X) n).1 < evaluate (expand (matrix X) (n+1)) ∧
    evaluate (expand (matrix X) (n+1)) < readTerm (exbOT.step (trioSource X) (n+1)).1 := by
  obtain ⟨x,hl,hr⟩ := row_roots X Y he hn hz
  rw [step_value X Y he,step_value X Y he,
    (hr n).value (.exp _ (standard X).1) (expand_ne_SRO (standard X).1 _)]
  exact mid_lt hl n

theorem row_bounds (he : X.1 = Y.1.addT Term.t1) (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = false) :
    Remaining.At (matrix X) := by
  have hx : X.1 ≠ .nil := by rw [he];exact TrioSucc.addT_one_ne_nil _
  have hot := (roots X hx).ot
  rw [Remaining.At,eval X hx]
  refine ⟨hot,?_⟩
  intro k
  let a := trioSource X
  have hf : isOT (fs (readTerm a.1) (natT k)) = true ∧
      fs (readTerm a.1) (natT k) < readTerm a.1 := by
    rcases cof_of_lt_Om1 _ hot ((read_lt _ _).mpr a.2.2) (by simp [trioSource,psiOmega,Term.psi,readTerm]) with h|h
    · rw [fs_eq_fsD_of_cof_succ _ h (natT k) z,← fs_eq_fsD_of_cof_succ _ h z z]
      exact fs_ot_lt hot ⟨rfl,by rw [h]⟩
    · exact fs_ot_lt hot ⟨isOT_natT k,by rw [h];exact ⟨k,rfl⟩⟩
  obtain ⟨n,hp⟩ := Term.exbOT_exists_le_step a (by simp [a,trioSource,psiOmega,Term.psi])
    ((read_ot (writeTerm (fs (readTerm a.1) (natT k)))).mp (by rw [read_write];exact hf.1))
    ((read_lt _ _).mp (by rw [read_write];exact hf.2))
  have ht := (read_le _ _).mpr hp
  rw [read_write] at ht
  let j := max n (k+1)
  refine ⟨j+1,by unfold j;omega,?_,?_⟩
  · obtain ⟨L,hh⟩ := expansion_prefix (matrix X) (show n+1 ≤ j+1 by unfold j;omega)
    have hh' := (initial (row_trace X Y he hn hz (j+1)).line ⟨L,hh.symm⟩).2
    exact ht.trans ((sandwich X Y he hn hz n).1.le.trans hh')
  have h := (sandwich X Y he hn hz j).2
  rw [step_value X Y he] at h
  exact h.trans ((term_upper X Y he _).trans_eq (eval X hx))

theorem first_inside (he : X.1 = Term.t1) : Fan.segment.Inside (state X) := by
  apply (Fan.segment.inside_iff Fan.contains_high _).mpr
  change ¬ TRIO.seqlex Fan.summit.1 (ofL (omegaIndexMatrix X.1))
  rw [he];intro h
  exact (by decide : ¬ Search.lex Fan.summit.1 (ofL (omegaIndexMatrix Term.t1)) = true) (Search.lex_iff.mpr h)

theorem local_data (hn : X.1 ≠ .nil) :
    Remaining.At (matrix X) ∧ ∀ n, Trace 0 (expand (matrix X) n) := by
  rcases Term.dom_eq_one_or_tw _ X.2.1 (Term.lt_trans X.2.2 te0_lt_tW) hn with hd|hd
  · obtain ⟨Y,he,_⟩ := previous X hd
    by_cases hy : Y.1 = .nil
    · rw [hy,Term.addT_nil_left] at he
      have hi := first_inside X he
      refine ⟨Stack.bounds Fan.segment hi (nonempty X hn),?_⟩
      intro n
      have hr : trio.Rel (trio.step (state X) n) (state X) := ⟨nonempty X hn,n,rfl⟩
      exact Locate.Fan.trace 0 (D := trio.step (state X) n)
        ((Fan.segment.inside_iff Fan.contains_high _).mp ((ReflTransGen.single hr).trans hi))
    cases hz : sZ Y.1 with
    | false => exact ⟨row_bounds X Y he hy hz,row_trace X Y he hy hz⟩
    | true => exact ⟨(double_closed X Y he hy hz).bounds (hit X hn) (nonempty X hn),double_trace X Y he hy hz⟩
  exact ⟨bounds X hd,output_limit X hd⟩

theorem step_hit (hn : X.1 ≠ .nil) (n : Nat) : ∃ b, Hit b (trio.step (state X) n) :=
  roundTrip_iff.mp ((local_data X hn).2 n).round

theorem local_drop (hn : X.1 ≠ .nil) (n : Nat) :
    evaluate (expand (matrix X) n) < readTerm (trioSource X).1 := by
  obtain ⟨b,hb⟩ := step_hit X hn n
  have hr : trio.Rel (trio.step (state X) n) (state X) := ⟨nonempty X hn,n,rfl⟩
  have hv := val_unique (evaluate_val (trio.step (state X) n).2.1 (trio.step (state X) n).2.2) hb.sound
  exact hv.trans_lt ((source_reach _ _).mp ((hb.reach (hit X hn)).mp (.single hr)))

#print axioms local_data
#print axioms sandwich
#print axioms local_drop
end Ytosk.Inverse.Index
