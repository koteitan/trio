import Inverse.CanopyDescent
import Inverse.CanopyReduction

/-! # Mutual cofinality of values for the combined converter -/
namespace Ytosk.Inverse.Canopy
open T Forest Relation
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open BMRank (rank Correct)
open Index.Extension (Regular)
variable {D : trio.State} {a : exbOT.State} {t : Term}

theorem regular (h : run? t = some D.1) : Regular D := by
  unfold run? at h
  split at h
  · obtain ⟨⟨B,hb,hi⟩,_⟩ := Arch.segment.run_iff.mp h
    have he : B = D := Subtype.ext hb
    subst B
    have ht := Arch.summit_tree.path Arch.summit rfl hi
    refine ⟨certified_local ht,?_,?_,Stack.bounds Arch.segment hi⟩
    · intro i
      by_cases hn : D.1 = []
      · rw [hn];rfl
      exact (ht.child hn i).1.data.2.2.ot
    intro i j hij
    by_cases hn : D.1 = []
    · rw [hn];exact le_rfl
    exact le_of_not_gt (fun e => (BMRank.le (expansion_reach D hij)).not_gt
      ((Woods.tree_lt (D:=trio.step D j) (E:=trio.step D i)
        (ht.child hn j).1 (ht.child hn i).1).mpr e))
  have hs := converted_steps h
  refine ⟨⟨hs.covers.1,?_⟩,hs.valid,hs.increasing.monotone,fun _ => hs.covers⟩
  rintro _ ⟨_,n,rfl⟩
  exact hs.lower n

theorem eval_run (h : run? t = some D.1) : evaluate D.1 = readTerm t :=
  val_unique (evaluate_val D.2.1 D.2.2) (run_sound h).2

theorem cofinal (h : run? t = some D.1) (hn : D.1 ≠ []) {y : T}
    (ho : isOT y = true) (hl : y < readTerm t) (k : Nat) :
    ∃ n ≥ k, y ≤ evaluate (expand D.1 n) := by
  have ha := (regular h).bounds hn
  unfold Remaining.At at ha
  rw [eval_run h] at ha
  have hz : readTerm t ≠ z := fun e => not_lt_z y (e ▸ hl)
  have hp : ∃ i, y ≤ fs (readTerm t) (natT i) := by
    rcases cof_of_lt_Om1 _ ha.1 (val_lt_Om1 (run_sound h).2) hz with hc|hc
    · exact ⟨0,le_fs_of_cof_succ hc hl _⟩
    obtain ⟨i,hh⟩ := fs_cof_omega _ ha.1 hc y ho hl
    exact ⟨i,hh.le⟩
  obtain ⟨i,hi⟩ := hp
  obtain ⟨n,_,hh,_⟩ := ha.2 i
  exact ⟨max k n,le_max_left _ _,hi.trans (hh.trans ((regular h).monotone (le_max_right _ _)))⟩

def child (D : trio.State) (i : Nat) := ofL ((bmsAllL 2).step (embed D) i).1

theorem child_eq (D : trio.State) (i : Nat) : child D i = expand D.1 (i+1) := by
  rw [child,embed,← expand_bridge D.2.1];exact ofL_toL _

theorem down (h : run? t = some D.1) (hn : D.1 ≠ []) (i : Nat) :
    isOT (evaluate (child D i)) = true ∧ evaluate (child D i) < readTerm t := by
  rw [child_eq,← eval_run h]
  exact ⟨(regular h).standard _,(regular h).localStep.2 _ ⟨hn,i+1,rfl⟩⟩

theorem interleave (h : run? a.1 = some D.1) (hn : D.1 ≠ []) :
    (∀ i k, ∃ j ≥ k, readTerm (exbOT.step a i).1 ≤ evaluate (child D j)) ∧
    (∀ j, ∃ i, evaluate (child D j) ≤ readTerm (exbOT.step a i).1) := by
  have ha : a.1 ≠ .nil := by
    intro he
    have hh := (down h hn 0).2
    rw [he] at hh
    exact not_lt_z _ hh
  constructor
  · intro i k
    have hr : exbOT.Rel (exbOT.step a i) a := ⟨ha,i,rfl⟩
    obtain ⟨j,hj,hl⟩ := cofinal h hn ((read_ot _).mpr (exbOT.step a i).2.1)
      ((source_reach _ _).mp (.single hr)) (k+1)
    exact ⟨j-1,by omega,by rw [child_eq,Nat.sub_add_cancel (by omega : 1 ≤ j)];exact hl⟩
  intro j
  obtain ⟨ho,hl⟩ := down h hn j
  obtain ⟨i,hi⟩ := Term.exbOT_exists_le_step a ha
    ((read_ot (writeTerm (evaluate (child D j)))).mp (by rwa [read_write]))
    ((read_lt _ _).mp (by rwa [read_write]))
  exact ⟨i,by simpa only [read_write] using (read_le _ _).mpr hi⟩

theorem value_sup (h : run? a.1 = some D.1) (hn : D.1 ≠ []) :
    Rewrite.rank Term.exbOT_wf a = ⨆ i : Nat, Order.succ (BMRank.value (evaluate (child D i))) := by
  rw [Rewrite.rank_def]
  apply le_antisymm
  · rw [IsWellFounded.rank_eq]
    refine Ordinal.iSup_le ?_
    rintro ⟨_,_,i,rfl⟩
    obtain ⟨j,_,hh⟩ := (interleave h hn).1 i 0
    have ht := BMRank.value_le ((read_ot _).mpr (exbOT.step a i).2.1) (down h hn j).1 hh
    rw [BMRank.value,write_read,← Term.rank_exbOT_eq_val (exbOT.step a i)] at ht
    exact (Order.succ_le_succ ht).trans (Ordinal.le_iSup _ j)
  apply Ordinal.iSup_le
  intro i
  obtain ⟨ho,hl⟩ := down h hn i
  have ht := (BMRank.value_lt ho ((read_ot _).mpr a.2.1)).mpr hl
  rw [Term.rank_exbOT_eq_val]
  exact Order.succ_le_iff.mpr (by simpa [BMRank.value] using ht)

theorem rank_of_copies (h : run? a.1 = some D.1) (hn : D.1 ≠ [])
    (hc : ∀ i, ∃ j ≥ i, Correct (trio.step D (j+1))) :
    Rewrite.rank (bmsAllL_wf 2) (embed D) = Term.val a.1 := by
  rw [embed,← bm4_rank,← write_read a.1]
  change rank D = BMRank.value (readTerm a.1)
  rw [BMRank.eqn D hn]
  have hv : BMRank.value (readTerm a.1) = ⨆ i : Nat, Order.succ (BMRank.value (evaluate (child D i))) := by
    rw [← value_sup h hn,Rewrite.rank_def,Term.rank_exbOT_eq_val,BMRank.value,write_read]
  apply le_antisymm
  · refine Ordinal.iSup_le fun i => ?_
    obtain ⟨j,hj,hj'⟩ := hc i
    have hl := (BMRank.le (expansion_reach D (by omega : i ≤ j+1))).trans_eq hj'.2
    exact Order.succ_le_iff.mpr (hl.trans_lt ((BMRank.value_lt hj'.1 ((read_ot _).mpr a.2.1)).mpr
      (by have hh := (down h hn j).2;rw [child_eq] at hh;exact hh)))
  rw [hv]
  refine Ordinal.iSup_le fun i => ?_
  obtain ⟨j,hj,hj'⟩ := hc i
  rw [child_eq]
  have hu := BMRank.value_le ((regular h).standard (i+1)) hj'.1
    ((regular h).monotone (Nat.succ_le_succ hj))
  exact (Order.succ_le_succ (hu.trans_eq hj'.2.symm)).trans (Ordinal.le_iSup _ (j+1))

#print axioms regular
#print axioms interleave
#print axioms value_sup
#print axioms rank_of_copies
end Ytosk.Inverse.Canopy
