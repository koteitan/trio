import Inverse.IndexDescent

/-! # The two suprema for every nonempty converted matrix -/
namespace Ytosk.Inverse.Index.Extension
open T Forest Locate Relation
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open BMRank (rank value Correct)
variable {a b : exbOT.State} {D E : trio.State} {X : exbE0.State} {n i j : Nat}

theorem value_eq (h : Domain a) (hn : (output _ h).1 ≠ []) :
    Rewrite.rank Term.exbOT_wf a = ⨆ i : Nat, Order.succ (value (evaluate (target h i))) := by
  rw [Rewrite.rank_def]
  apply le_antisymm
  · rw [IsWellFounded.rank_eq]
    refine Ordinal.iSup_le ?_
    rintro ⟨_,_,i,rfl⟩
    obtain ⟨j,_,hh⟩ := (interleave h hn).1 i 0
    have ht := BMRank.value_le ((read_ot _).mpr (exbOT.step a i).2.1) (downward h hn j).1 hh
    rw [value,write_read,← Term.rank_exbOT_eq_val (exbOT.step a i)] at ht
    exact (Order.succ_le_succ ht).trans (Ordinal.le_iSup _ j)
  apply Ordinal.iSup_le
  intro i
  obtain ⟨ho,hl⟩ := downward h hn i
  have ht := (BMRank.value_lt ho ((read_ot _).mpr a.2.1)).mpr hl
  rw [Term.rank_exbOT_eq_val]
  exact Order.succ_le_iff.mpr (by simpa [BMRank.value] using ht)

theorem matrix_eq (h : Domain a) (hn : (output _ h).1 ≠ []) :
    Rewrite.rank (bmsAllL_wf 2) (raw _ h) =
      ⨆ i : Nat, Order.succ (rank (trio.step (output _ h) (i+1))) := by
  rw [raw,embed,← bm4_rank]
  change rank (output _ h) = _
  rw [BMRank.eqn _ hn]
  apply le_antisymm
  · refine Ordinal.iSup_le fun i => le_trans ?_ (Ordinal.le_iSup _ i)
    exact Order.succ_le_succ (BMRank.le (expansion_reach _ (Nat.le_succ _)))
  exact Ordinal.iSup_le fun i => Ordinal.le_iSup _ (i+1)

theorem sup_iff (h : Domain a) (hn : (output _ h).1 ≠ []) :
    EqualRank _ h ↔
    (∀ i, ∃ j, rank (trio.step (output _ h) (i+1)) ≤ value (evaluate (target h j))) ∧
    (∀ i, ∃ j, value (evaluate (target h i)) ≤ rank (trio.step (output _ h) (j+1))) := by
  rw [EqualRank,matrix_eq h hn,value_eq h hn,le_antisymm_iff]
  simp only [Ordinal.iSup_le_iff,Order.succ_le_iff,Ordinal.lt_iSup_iff,Order.lt_succ_iff]

theorem rank_of_copies (h : Domain a)
    (hc : ∀ i, ∃ j ≥ i, Correct (trio.step (output _ h) (j+1))) : EqualRank _ h := by
  by_cases hn : (output _ h).1 = []
  · apply (rank_iff _).mpr
    obtain ⟨j,_,hj⟩ := hc 0
    have he : trio.step (output _ h) (j+1) = output _ h := by
      apply Subtype.ext
      change expand _ _ = _
      rw [hn];rfl
    rwa [he] at hj
  apply (sup_iff h hn).mpr
  have he (i : Nat) : ∃ j ≥ i, rank (trio.step (output _ h) (j+1)) = value (evaluate (target h j)) := by
    obtain ⟨j,hj,_,hh⟩ := hc i
    exact ⟨j,hj,by rw [target_eq];exact hh⟩
  constructor
  · intro i
    obtain ⟨j,hj,hh⟩ := he i
    exact ⟨j,(BMRank.le (expansion_reach _ (Nat.succ_le_succ hj))).trans_eq hh⟩
  intro i
  obtain ⟨j,hj,hh⟩ := he i
  refine ⟨j,(BMRank.value_le (downward h hn i).1 (downward h hn j).1 ?_).trans_eq hh.symm⟩
  rw [target_eq,target_eq]
  exact (regular h).monotone (Nat.succ_le_succ hj)

#print axioms value_eq
#print axioms matrix_eq
#print axioms sup_iff
#print axioms rank_of_copies
end Ytosk.Inverse.Index.Extension

