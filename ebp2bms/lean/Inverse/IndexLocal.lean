import Inverse.IndexBounds

/-! # Cofinality and the rank recurrence at positive indices -/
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

open BMRank (rank value)

theorem monotone (hn : X.1 ≠ .nil) {n m : Nat} (h : n ≤ m) :
    evaluate (expand (matrix X) n) ≤ evaluate (expand (matrix X) m) := by
  obtain ⟨b,hb⟩ := step_hit X hn n
  obtain ⟨c,hc⟩ := step_hit X hn m
  have ev (i : Nat) := evaluate_val (trio.step (state X) i).2.1 (trio.step (state X) i).2.2
  exact (val_unique (ev n) hb.sound).trans_le ((hb.le hc (expansion_reach _ h)).trans_eq
    (val_unique (ev m) hc.sound).symm)

theorem cofinal (hn : X.1 ≠ .nil) (hy : isOT b = true) (hl : b < readTerm (trioSource X).1)
    (k : Nat) : ∃ n ≥ k, b ≤ evaluate (expand (matrix X) n) := by
  have ha := (local_data X hn).1
  unfold Remaining.At at ha
  rw [eval X hn] at ha
  have hz : readTerm (trioSource X).1 ≠ z := fun e => not_lt_z b (e ▸ hl)
  have hp : ∃ i, b ≤ fs (readTerm (trioSource X).1) (natT i) := by
    rcases cof_of_lt_Om1 _ ha.1 (val_lt_Om1 (hit X hn).sound) hz with hc|hc
    · exact ⟨0,le_fs_of_cof_succ hc hl _⟩
    obtain ⟨i,hh⟩ := fs_cof_omega _ ha.1 hc b hy hl
    exact ⟨i,hh.le⟩
  obtain ⟨i,hi⟩ := hp
  obtain ⟨n,_,hh,_⟩ := ha.2 i
  exact ⟨max k n,le_max_left _ _,hi.trans (hh.trans (monotone X hn (le_max_right _ _)))⟩

def target (n : Nat) := ofL ((bmsAllL 2).step (exbToTrio (trioSource X)) n).1

theorem target_eq (n : Nat) : target X n = expand (matrix X) (n+1) := by
  have he := expand_bridge (state X).2.1 n
  unfold target
  rw [← embed_eq,embed,← he]
  exact ofL_toL _

theorem interleave (hn : X.1 ≠ .nil) :
    (∀ i, ∃ n, readTerm (exbOT.step (trioSource X) i).1 ≤ evaluate (target X n)) ∧
    (∀ n, ∃ i, evaluate (target X n) ≤ readTerm (exbOT.step (trioSource X) i).1) := by
  have hne : (trioSource X).1 ≠ .nil := by simp [trioSource,psiOmega,Term.psi]
  constructor
  · intro i
    have hr : exbOT.Rel (exbOT.step (trioSource X) i) (trioSource X) := ⟨hne,i,rfl⟩
    obtain ⟨n,hn',hl⟩ := cofinal X hn ((read_ot _).mpr (exbOT.step (trioSource X) i).2.1)
      ((source_reach _ _).mp (.single hr)) 1
    exact ⟨n-1,by rw [target_eq,Nat.sub_add_cancel hn'];exact hl⟩
  intro n
  rw [target_eq]
  obtain ⟨b,hb⟩ := step_hit X hn (n+1)
  have he : evaluate (expand (matrix X) (n+1)) = readTerm b.1 :=
    val_unique (evaluate_val (trio.step (state X) (n+1)).2.1 (trio.step (state X) (n+1)).2.2) hb.sound
  obtain ⟨i,hi⟩ := Term.exbOT_exists_le_step (trioSource X) hne b.2.1
    ((read_lt _ _).mp (he.symm.trans_lt (local_drop X hn _)))
  exact ⟨i,he.trans_le ((read_le _ _).mpr hi)⟩

theorem step_ot (hn : X.1 ≠ .nil) (n : Nat) :
    isOT (evaluate (expand (matrix X) n)) = true :=
  by
    have hr := ((local_data X hn).2 n).line.read _ le_rfl
    rw [List.take_length] at hr
    exact hr.2.ot

theorem value_eq (hn : X.1 ≠ .nil) :
    Rewrite.rank Term.exbOT_wf (trioSource X) =
      ⨆ n : Nat, Order.succ (value (evaluate (target X n))) := by
  rw [Rewrite.rank_def,Term.rank_exbOT_eq_val]
  apply le_antisymm
  · apply le_of_forall_lt
    intro α hα
    obtain ⟨b,hb⟩ := Common.terms.surjective ⟨α,hα.trans (Common.term_below (trioSource X))⟩
    have he : Term.val b.1 = α := congrArg Subtype.val hb
    have ho := (read_ot _).mpr b.2.1
    obtain ⟨n,hh,hl⟩ := cofinal X hn ho ((read_lt _ _).mpr
      (Term.lt_of_val_lt_OT b.2.1 (trioSource X).2.1 (he.trans_lt hα))) 1
    apply Ordinal.lt_iSup_iff.mpr
    refine ⟨n-1,Order.lt_succ_iff.mpr ?_⟩
    rw [target_eq,Nat.sub_add_cancel hh,← he]
    simpa [BMRank.value] using BMRank.value_le ho (step_ot X hn n) hl
  apply Ordinal.iSup_le
  intro n
  rw [target_eq]
  have ht := (BMRank.value_lt (step_ot X hn (n+1)) (roots X hn).ot).mpr (local_drop X hn _)
  exact Order.succ_le_iff.mpr (by simpa [BMRank.value] using ht)

theorem rank_of_steps (hn : X.1 ≠ .nil)
    (h : ∀ n, rank (trio.step (state X) (n+1)) = value (evaluate (expand (matrix X) (n+1)))) :
    TrioRankAt X := by
  unfold TrioRankAt
  rw [← embed_eq,embed,← bm4_rank (state X),value_eq X hn]
  change rank (state X) = _
  rw [BMRank.eqn (state X) (nonempty X hn)]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    refine le_trans ?_ (Ordinal.le_iSup (fun i => Order.succ (value (evaluate (target X i)))) n)
    rw [target_eq,← h]
    exact Order.succ_le_succ (BMRank.le (expansion_reach _ (Nat.le_succ _)))
  apply Ordinal.iSup_le
  intro n
  rw [target_eq,← h]
  exact Ordinal.le_iSup (fun i => Order.succ (rank (trio.step (state X) i))) (n+1)

#print axioms interleave
#print axioms value_eq
#print axioms rank_of_steps
end Ytosk.Inverse.Index
