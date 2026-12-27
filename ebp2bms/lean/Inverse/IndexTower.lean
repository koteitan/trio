import Inverse.IndexReplay

/-! # Reachability of all the tower matrices and rank at successor indices -/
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

variable (he : X.1 = Y.1.addT Term.t1)

def rawTower (he : X.1 = Y.1.addT Term.t1) (n : Nat) : (bmsAllL 2).State :=
  ⟨towerMatrix Y.1 n,by
    rcases (trioStdL_iff _).mp (tower_standard X Y he n) with h|⟨M,_,h⟩
    · rw [h];simp
    rw [h];exact (asBms M).2⟩

theorem tower_reach (n : Nat) :
    TransGen (bmsAllL 2).Rel (rawTower X Y he n) (exbToTrio (trioSource X)) :=
  (trio_transGen_iff _ _ (TrioCofPsi.trioStdL_omegaIndexMatrix X)
    (tower_standard X Y he n)).mpr ((TrioSucc.trioPsi_fs_succ X Y.1 he).2.2.1 n)

theorem tower_order (m n : Nat) :
    TransGen (bmsAllL 2).Rel (rawTower X Y he m) (rawTower X Y he n) ↔
      TransGen exbOT.Rel (exbOT.step (trioSource X) m) (exbOT.step (trioSource X) n) := by
  rw [trio_transGen_iff _ _ (tower_standard X Y he n) (tower_standard X Y he m),
    source_reach,read_lt]
  change towerMatrix Y.1 m < towerMatrix Y.1 n ↔
    Term.fs (psiOmega X.1) (Term.idx (psiOmega X.1) m) <
    Term.fs (psiOmega X.1) (Term.idx (psiOmega X.1) n)
  rw [he,TrioSucc.fs_psiOmega_succ,TrioSucc.fs_psiOmega_succ,TrioSucc.towerMatrix_lt_iff]

theorem tower_cofinal (C : (bmsAllL 2).State)
    (h : (bmsAllL 2).Rel C (exbToTrio (trioSource X))) (i : Nat) :
    ∃ n > i, TransGen (bmsAllL 2).Rel C (rawTower X Y he n) := by
  obtain ⟨_,k,rfl⟩ := h
  obtain ⟨m,hm⟩ := (TrioSucc.trioPsi_fs_succ X Y.1 he).2.2.2.2 k
  let n := max i m + 1
  have hl := TrioSucc.towerMatrix_strictMono Y.1 (show m < n by unfold n;omega)
  refine ⟨n,by unfold n;omega,(trio_transGen_iff _ _ (tower_standard X Y he n)
    (.step _ (TrioCofPsi.trioStdL_omegaIndexMatrix X))).mpr ?_⟩
  change expandRL 3 k (omegaIndexMatrix X.1) < towerMatrix Y.1 n
  rcases hm with h|h
  · exact h.trans_lt hl
  exact lt_trans h hl

/-- An unbounded set of positive tower heights suffices. -/
theorem tower_rank (h : ∀ i, ∃ n > i, Rewrite.rank (bmsAllL_wf 2) (rawTower X Y he n) =
    Rewrite.rank Term.exbOT_wf (exbOT.step (trioSource X) n)) : TrioRankAt X := by
  unfold TrioRankAt
  simp only [Rewrite.rank_def] at *
  have ht (i n : Nat) (hi : i < n) :
      TransGen (bmsAllL 2).Rel (rawTower X Y he i) (rawTower X Y he n) :=
    (trio_transGen_iff _ _ (tower_standard X Y he n) (tower_standard X Y he i)).mpr
      (TrioSucc.towerMatrix_strictMono Y.1 hi)
  apply le_antisymm
  · rw [IsWellFounded.rank_eq]
    refine Ordinal.iSup_le ?_
    rintro ⟨c,hc⟩
    obtain ⟨i,_,hi⟩ := tower_cofinal X Y he c hc 0
    obtain ⟨n,hn,hh⟩ := h i
    have hl := rank_lt_of_transGen (hi.trans (ht i n hn))
    rw [hh] at hl
    exact Order.succ_le_of_lt (hl.trans (IsWellFounded.rank_lt_of_rel
      (show exbOT.Rel (exbOT.step (trioSource X) n) (trioSource X) from
        ⟨show (trioSource X).1 ≠ .nil by simp [trioSource,psiOmega,Term.psi],n,rfl⟩)))
  rw [IsWellFounded.rank_eq]
  refine Ordinal.iSup_le ?_
  rintro ⟨_,_,i,rfl⟩
  obtain ⟨n,hn,hh⟩ := h i
  have hl := rank_lt_of_transGen ((tower_order X Y he i n).mp (ht i n hn))
  rw [← hh] at hl
  exact Order.succ_le_of_lt (hl.trans (rank_lt_of_transGen (tower_reach X Y he n)))

#print axioms tower_reach
#print axioms tower_order
#print axioms tower_cofinal
#print axioms tower_rank
end Ytosk.Inverse.Index
