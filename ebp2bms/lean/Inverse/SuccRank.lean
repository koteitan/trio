import Inverse.SuccActual

/-! # Rank comparisons using the copy counts at successor towers -/
namespace Ytosk.Inverse.Index.SuccTower
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open Extension (next member)
variable {M P N Q : Mat} {ρ : Valn} {a b s x y : T} {n m d p r i j k t : Nat}
variable (X : exbE0.State)

open BMRank (rank value Correct)
open Extension (EqualRank member_dom)

theorem raw_ot (n j : Nat) : isOT (evaluate (rawStep X n j)) = true := by
  rw [raw_eq]
  cases j with
  | zero =>
    change isOT (evaluate (trio.step (output X (n+1)) 1).1) = true
    rw [first,before];exact value_ot _ _
  | succ j => rw [evaluated];exact block_ot _ _ _

theorem value_between (n j : Nat) :
    value (evaluate (rawStep X n j)) < IsWellFounded.rank exbOT.Rel (exbOT.step (source X n) j) ∧
    IsWellFounded.rank exbOT.Rel (exbOT.step (source X n) j) < value (evaluate (rawStep X n (j+1))) := by
  have ho := (read_ot _).mpr (exbOT.step (source X n) j).2.1
  have h := raw_between X n j
  rw [Term.rank_exbOT_eq_val]
  have lo := (BMRank.value_lt (raw_ot X n _) ho).mpr h.1
  have hi := (BMRank.value_lt ho (raw_ot X n _)).mpr h.2
  simpa only [value,write_read] using And.intro lo hi

theorem value_eq (n : Nat) :
    Rewrite.rank Term.exbOT_wf (source X n) =
    ⨆ j : Nat, Order.succ (value (evaluate (rawStep X n j))) := by
  rw [Rewrite.rank_def,IsWellFounded.rank_eq]
  apply le_antisymm
  · apply Ordinal.iSup_le
    rintro ⟨_,_,i,rfl⟩
    exact Order.succ_le_of_lt (lt_of_lt_of_le ((value_between X n i).2.trans (Order.lt_succ _))
      (Ordinal.le_iSup _ (i+1)))
  apply Ordinal.iSup_le
  intro j
  have hr : exbOT.Rel (exbOT.step (source X n) j) (source X n) := by
    refine ⟨?_,j,rfl⟩
    change (source X n).1 ≠ .nil
    rw [source,Extension.member_eq];intro h;cases h
  exact Order.succ_le_of_lt (lt_of_lt_of_le ((value_between X n j).1.trans (Order.lt_succ _))
    (Ordinal.le_iSup _ (⟨_,hr⟩ : {b // exbOT.Rel b (source X n)})))

theorem output_nonempty (n : Nat) : (output X n).1 ≠ [] := by
  obtain ⟨P,d,r,h,_⟩ := description X
  simp [h,cell]

theorem rank_eq (n : Nat) :
    rank (output X (n+1)) = ⨆ j : Nat, Order.succ (rank (trio.step (output X (n+1)) (j+1))) := by
  rw [BMRank.eqn _ (output_nonempty X _)]
  apply le_antisymm
  · refine Ordinal.iSup_le fun j => le_trans ?_ (Ordinal.le_iSup _ j)
    exact Order.succ_le_succ (BMRank.le (expansion_reach _ (Nat.le_succ _)))
  exact Ordinal.iSup_le fun j => Ordinal.le_iSup _ (j+1)

theorem rank_iff (n : Nat) : EqualRank _ (member_dom (next X) (n+1)) ↔
    (∀ i, ∃ j, rank (trio.step (output X (n+1)) (i+1)) ≤ value (evaluate (rawStep X n j))) ∧
    (∀ i, ∃ j, value (evaluate (rawStep X n i)) ≤ rank (trio.step (output X (n+1)) (j+1))) := by
  rw [EqualRank,Extension.raw,embed,← bm4_rank]
  change rank (output X (n+1)) = Rewrite.rank Term.exbOT_wf (source X n) ↔ _
  rw [value_eq,rank_eq,le_antisymm_iff]
  simp only [Ordinal.iSup_le_iff,Order.succ_le_iff,Ordinal.lt_iSup_iff,Order.lt_succ_iff]

theorem rank_at (n : Nat)
    (h : ∀ i, ∃ j ≥ i, Correct (trio.step (output X (n+1)) (j+1))) :
    EqualRank _ (member_dom (next X) (n+1)) := by
  apply (rank_iff X n).mpr
  have he (i : Nat) : ∃ j ≥ i,
      rank (trio.step (output X (n+1)) (j+1)) = value (evaluate (rawStep X n j)) := by
    obtain ⟨j,hj,_,hc⟩ := h i
    exact ⟨j,hj,by rw [raw_eq];exact hc⟩
  constructor
  · intro i
    obtain ⟨j,hj,hh⟩ := he i
    exact ⟨j,(BMRank.le (expansion_reach _ (Nat.succ_le_succ hj))).trans_eq hh⟩
  intro i
  obtain ⟨j,hj,hh⟩ := he i
  exact ⟨j,(BMRank.value_le (raw_ot X n i) (raw_ot X n j) ((strict X n).monotone hj)).trans_eq hh.symm⟩

theorem successor_rank
    (h : ∀ i, ∃ n ≥ i, ∀ j, ∃ k ≥ j, Correct (trio.step (output X (n+1)) (k+1))) :
    Googology.Goals.TrioRankAt (next (next X)) := by
  apply tower_rank _ (next X) rfl
  intro i
  obtain ⟨n,hn,hh⟩ := h i
  have he := rank_at X n hh
  rw [EqualRank,Extension.raw_member] at he
  exact ⟨n+1,by omega,he⟩

#print axioms value_eq
#print axioms rank_iff
#print axioms successor_rank
end Ytosk.Inverse.Index.SuccTower
