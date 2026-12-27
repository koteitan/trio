import Inverse.NextConvert

/-! # Rank induction from the executable second layer -/
namespace Ytosk.Inverse.Index.NextLayer
open T Forest Locate Relation
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open BMRank (rank value Correct)
variable {a b : exbOT.State} {D E : trio.State} {X : exbE0.State} {n i j : Nat}
open Extension (member member_dom next)
open Googology.Goals
variable {Y : exbE0.State} {m k : Nat}

open Extension (Domain EqualRank)

theorem rank_of_children (ha : Domain a)
    (ih : ∀ b (D : trio.State), exbOT.Rel b a → convert? b.1 = some D.1 →
      Rewrite.rank (bmsAllL_wf 2) (embed D) = Rewrite.rank Term.exbOT_wf b) :
    EqualRank _ ha := by
  simp only [EqualRank,Rewrite.rank_def] at *
  apply le_antisymm
  · rw [IsWellFounded.rank_eq]
    refine Ordinal.iSup_le ?_
    rintro ⟨C,hc⟩
    obtain ⟨b,D,hb,hD,hr⟩ := cofinal_at ha hc
    apply Order.succ_le_of_lt
    have hh : IsWellFounded.rank (bmsAllL 2).Rel C ≤ IsWellFounded.rank (bmsAllL 2).Rel (embed D) := by
      rcases reflTransGen_iff_eq_or_transGen.mp hr with e|h
      · rw [e]
      exact (rank_lt_of_transGen h).le
    rw [ih b D hb hD] at hh
    exact hh.trans_lt (IsWellFounded.rank_lt_of_rel hb)
  rw [IsWellFounded.rank_eq]
  refine Ordinal.iSup_le ?_
  rintro ⟨c,hc⟩
  obtain ⟨b,D,hb,hD,hr⟩ := covers ha hc
  apply Order.succ_le_of_lt
  have hh : IsWellFounded.rank exbOT.Rel c ≤ IsWellFounded.rank exbOT.Rel b := by
    rcases reflTransGen_iff_eq_or_transGen.mp hr with e|h
    · rw [e]
    exact (rank_lt_of_transGen h).le
  rw [← ih b D hb hD.convert] at hh
  exact hh.trans_lt (rank_lt_of_transGen ((hD.reach (.old ha)).mpr (.single hb)))

theorem rank_of_points
    (hc : ∀ X n b D, Point X n b D → Correct D)
    (a : exbOT.State) (ha : Domain a) : EqualRank _ ha := by
  induction a using Term.exbOT_wf.induction with
  | h a ih =>
    apply rank_of_children ha
    intro b D hr ht
    obtain ⟨b',D',g,he,hm⟩ := convert_iff.mp ht
    have he' : b' = b := Subtype.ext he
    subst b'
    have hm' : D' = D := Subtype.ext hm
    subst D'
    cases g with
    | point h =>
      obtain ⟨_,hv⟩ := hc _ _ _ _ h
      have he := val_unique (evaluate_val D.2.1 D.2.2) h.val
      rw [he,value,write_read] at hv
      rw [embed,← bm4_rank,Rewrite.rank_def Term.exbOT_wf,Term.rank_exbOT_eq_val]
      exact hv
    | base h =>
      rcases h.range with hd|hl
      · rw [h.hit.unique (Extension.search hd)]
        exact ih _ hr hd
      have hh := ((below_first.mp hl).le.trans first_lt)
      have hv := (Locate.Fan.rank_iff (.inl hh)).mp (Locate.run_iff.mp h.hit)
      rw [Rewrite.rank_def Term.exbOT_wf,Term.rank_exbOT_eq_val]
      exact hv

#print axioms rank_of_children
#print axioms rank_of_points
end Ytosk.Inverse.Index.NextLayer

