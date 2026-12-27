import Inverse.LocateClosed

/-! # Rank comparison from successful searches on both sets of children -/
namespace Ytosk.Inverse.Locate
open T Forest Relation
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
open BMRank (rank Correct value)
variable {D E : trio.State} {a b : exbOT.State}

theorem Hit.correct_iff (h : Hit a D) : Correct D ↔ rank D = Term.val a.1 := by
  rw [Correct,val_unique (evaluate_val D.2.1 D.2.2) h.sound,value,write_read,
    and_iff_right ((read_ot _).mpr a.2.1)]

theorem Hit.ranks (h : Hit a D) (g : Hit b E) : rank D < rank E ↔ Term.val a.1 < Term.val b.1 := by
  have hh := h.compare_rank g
  rw [embed,embed,← bm4_rank,← bm4_rank] at hh
  exact hh

/-- Correct witnesses can be taken anywhere above each expansion and below the
parent, including inside the interval between two consecutive expansions. -/
theorem rank_of_cofinal (h : Hit a D)
    (hin : ∀ b, exbOT.Rel b a → ∃ E, Hit b E)
    (hout : ∀ E, trio.Rel E D → ∃ C, rank E ≤ rank C ∧ rank C < rank D ∧
      Correct C ∧ ∃ c, Hit c C) : Correct D := by
  rw [h.correct_iff]
  apply le_antisymm
  · by_cases hn : D.1 = []
    · rw [BMRank.empty hn];exact zero_le
    rw [BMRank.eqn D hn]
    apply Ordinal.iSup_le
    intro i
    obtain ⟨C,he,hl,hc,c,hc'⟩ := hout _ ⟨hn,i,rfl⟩
    apply Order.succ_le_of_lt
    apply he.trans_lt
    rw [hc'.correct_iff.mp hc]
    exact (hc'.ranks h).mp hl
  rw [← Term.rank_exbOT_eq_val a,IsWellFounded.rank_eq]
  apply Ordinal.iSup_le
  rintro ⟨b,hb⟩
  obtain ⟨E,g⟩ := hin b hb
  have hl := BMRank.lt ((g.reach h).mpr (.single hb))
  have hn : D.1 ≠ [] := by intro e;rw [BMRank.empty e] at hl;exact (not_lt_of_ge zero_le hl)
  rw [BMRank.eqn D hn,Ordinal.lt_iSup_iff] at hl
  obtain ⟨i,hi⟩ := hl
  obtain ⟨C,he,hu,hc,c,hc'⟩ := hout _ ⟨hn,i,rfl⟩
  have hle := (Order.lt_succ_iff.mp hi).trans he
  rw [Term.rank_exbOT_eq_val]
  apply Order.succ_le_of_lt
  have hh : Term.val b.1 ≤ Term.val c.1 :=
    le_of_not_gt (fun hall => hle.not_gt ((hc'.ranks g).mpr hall))
  exact hh.trans_lt (by rw [← hc'.correct_iff.mp hc];exact hu)

theorem Closed.correct (hh : Closed a D) (h : Hit a D)
    (hs : ∀ i, ∃ j ≥ i, Correct (trio.step D j)) : Correct D := by
  apply rank_of_cofinal h hh.input
  rintro _ ⟨hn,i,rfl⟩
  obtain ⟨j,hj,hc⟩ := hs i
  have hr : trio.Rel (trio.step D j) D := ⟨hn,j,rfl⟩
  exact ⟨_,BMRank.le (expansion_reach _ hj),BMRank.decrease hr,hc,hh.output _ hr⟩

#print axioms rank_of_cofinal
#print axioms Closed.correct
end Ytosk.Inverse.Locate

