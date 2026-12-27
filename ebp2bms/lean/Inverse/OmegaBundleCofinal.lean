import Inverse.OmegaBundleGap

/-! # Exact cofinality criterion on the third domain -/
namespace Ytosk.Inverse.Index.NextLayer
open T Forest Locate Relation
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open BMRank (rank value Correct)
variable {a b : exbOT.State} {D E : trio.State} {X : exbE0.State} {n i j : Nat}
open Extension (member member_dom next Domain zero omegaIndex)
open Googology.Goals
namespace Deeper
open Grove.Diagonal (roof ceiling segment)
open OmegaTower (source)
open OmegaTower.Bundle (origin)
variable {k m : Nat} {x : T} {α : Term} {M : Mat}

theorem admits_iff : Admits a ↔ ∃ D, Pair a D := by
  refine ⟨?_,fun ⟨_,h⟩ => h.admits⟩
  intro ha
  obtain ⟨_,he⟩ := Option.isSome_iff_exists.mp (accepted ha)
  obtain ⟨b,D,h,ht,_⟩ := sound he
  obtain rfl : b = a := Subtype.ext ht
  exact ⟨_,h⟩

def Cofinal (a : exbOT.State) (D : trio.State) :=
  ∀ C, (bmsAllL 2).Rel C (embed D) →
    ∃ b, exbOT.Rel b a ∧ ∃ E, Pair b E ∧ ReflTransGen (bmsAllL 2).Rel C (embed E)

theorem Pair.cofinal (p : Pair a D) (ha : Supported a) : Cofinal a D := by
  intro C hr
  rcases ha with h|h|⟨h,hl⟩
  · rw [p.unique (.inl (.old h))] at hr
    obtain ⟨b,E,hb,he,hu⟩ := NextLayer.cofinal h hr
    exact ⟨_,hb,_,.inl he,hu⟩
  · have hh := p.hit (lower h)
    have hi : segment.Inside D := by
      have he := (Grove.Diagonal.endpoint.iff_run ((Grove.Diagonal.domain a).mpr h)).mp hh
      exact (segment.inside_iff Grove.Diagonal.contains_high D).mpr (Grove.Diagonal.run_iff.mp he).2.2.1
    have hc : Locate.Closed a D := by
      constructor
      · intro b hb
        have hl := ((source_reach _ _).mp (.single hb)).le.trans h
        exact ⟨_,Grove.Diagonal.endpoint.hit ⟨b,(Grove.Diagonal.domain b).mpr hl⟩⟩
      intro B hb
      exact roundTrip_iff.mp (Grove.Diagonal.endpoint.down ((ReflTransGen.single hb).trans hi))
    obtain ⟨b,hb,E,he,hu⟩ := hc.raw_cofinal hh hr
    have ht := ((source_reach _ _).mp (.single hb)).le.trans h
    exact ⟨_,hb,_,.inr ⟨.inr (.inl ht),lower ht,he⟩,hu⟩
  obtain ⟨E,g⟩ := range_iff.mp h
  rw [p.unique (.inl g)] at hr
  obtain ⟨b,hb,F,hf,hu⟩ := cofinal_at g hl hr
  exact ⟨_,hb,_,spec.mp hf,hu⟩

theorem Pair.gap (p : Pair a D) (hn : ¬ Supported a) :
    ∃ C, (bmsAllL 2).Rel C (embed D) ∧
      ∀ b E, Pair b E → readTerm b.1 < readTerm a.1 → TransGen (bmsAllL 2).Rel (embed E) C := by
  obtain ⟨b,hb,hl,hu⟩ := isolate p.admits hn
  obtain ⟨E,g⟩ := admits_iff.mp hb
  have hm := (g.order p).mpr hl
  have he : D.1 ≠ [] := by
    intro he;rw [BMRank.empty he] at hm
    exact (not_lt_of_ge zero_le hm)
  have hv : Locate.live D.1 := by
    intro h
    obtain ⟨x,hx⟩ := last_zero he h p.val
    exact nonsucc p.admits hn x hx
  obtain ⟨i,hi⟩ := Extension.intermediate hv hm
  refine ⟨embed (trio.step D (i+1)),⟨?_,i,expand_bridge D.2.1 i⟩,?_⟩
  · change toL D.1 ≠ []
    simpa [toL] using he
  intro c F h hc
  exact Extension.raw_reach.mpr
    (lt_of_le_of_lt (le_of_not_gt (fun e => (hu _ h.admits hc).not_gt ((g.order h).mp e))) hi)

theorem Pair.cofinal_iff (p : Pair a D) : Cofinal a D ↔ Supported a := by
  refine ⟨?_,p.cofinal⟩
  intro h
  by_contra hn
  obtain ⟨C,hc,hu⟩ := p.gap hn
  obtain ⟨b,hb,E,g,hr⟩ := h C hc
  have ht := rank_lt_of_transGen (hu b E g ((source_reach _ _).mp (.single hb)))
  rcases reflTransGen_iff_eq_or_transGen.mp hr with rfl|hr
  · exact lt_irrefl _ ht
  exact ht.not_gt (rank_lt_of_transGen hr)

theorem Pair.closed_iff (p : Pair a D) :
    (∀ b, exbOT.Rel b a → (convert? b.1).isSome = true) ↔ Cofinal a D := by
  rw [p.cofinal_iff,← Deeper.closed_iff p.admits]
  refine ⟨fun h b hb => ?_,fun h b hb => accepted (h b hb)⟩
  obtain ⟨c,hc,he⟩ := accepted_iff.mp (h b hb)
  exact (show c = b from Subtype.ext he) ▸ hc

theorem Pair.missing (p : Pair a D) (hn : ¬ Supported a) :
    ∃ C, (bmsAllL 2).Rel C (embed D) ∧ ∀ b E, Pair b E → embed E ≠ C := by
  obtain ⟨C,hc,hu⟩ := p.gap hn
  refine ⟨_,hc,?_⟩
  intro b E g he
  rw [← he] at hc hu
  have hl := (g.reach p).mp (.single hc)
  exact lt_irrefl _ (rank_lt_of_transGen (hu _ _ g ((source_reach _ _).mp hl)))

#print axioms Pair.cofinal_iff
#print axioms Pair.closed_iff
#print axioms Pair.missing


theorem fresh (n i j : Nat) (hj : (if i = 0 then 1 else 0) < j) :
    ¬ Supported (exbOT.step (parent n i) j) := by
  have hh : readTerm (earlier n i).1 < readTerm (exbOT.step (parent n i) j).1 := by
    cases i with
    | zero =>
      rw [earlier,← one_eq]
      exact inc n 0 hj
    | succ i =>
      rw [earlier,← OmegaTower.first_term];exact inc n (i+1) hj
  have hn : ¬ Range (exbOT.step (parent n i) j) := by
    intro h
    exact hh.not_ge (predecessor h ((source_reach _ _).mp (.single (Input.rel ⟨n,i,j⟩))))
  have he : ceiling < readTerm (exbOT.step (parent n i) j).1 := by
    cases i with
    | zero =>
      cases n with
      | zero =>
        apply lt_of_lt_of_le _ ((inc 0 0).monotone (show 2 ≤ j from hj))
        change ceiling < readTerm (exbOT.step (origin 0) 2).1
        rw [OmegaTower.Bundle.actual];decide
      | succ n =>
        have hl := (source_reach _ _).mp (show TransGen exbOT.Rel Joined.rightEnd (member omegaIndex 2)
          from .single ⟨LinkCell.Aligned.ne,0,rfl⟩)
        exact (((Joined.right_lt.trans hl).trans_le ((Joined.levels _).monotone
          (by omega : 2 ≤ n+1+1)))).trans hh
    | succ i =>
      have hl : readTerm Joined.leftEnd.1 < readTerm (earlier n (i+1)).1 :=
        ((Joined.levels _).monotone (by omega : 1 ≤ n+1)).trans_lt
          (mid (X:=omegaIndex) (by decide) _ _)
      obtain ⟨E,g⟩ := range_iff.mp (earlier_range n (i+1))
      exact (Joined.right_lt.trans_le ((Joined.gap g).resolve_left hl.not_ge)).trans hh
  rintro (h|h|⟨h,_⟩)
  · exact hn (.inr (.inl h))
  · exact he.not_ge h
  exact hn h

theorem fresh_iff (n i j : Nat) :
    Supported (exbOT.step (parent n i) j) ↔ j ≤ (if i = 0 then 1 else 0) := by
  refine ⟨fun h => le_of_not_gt (fun e => fresh n i j e h),?_⟩
  intro hj
  refine .inr (.inr ⟨?_,?_⟩)
  · cases i with
    | zero =>
      change Range (exbOT.step (origin n) j)
      change j ≤ 1 at hj
      interval_cases j
      · rw [OmegaTower.Bundle.source_zero];exact (Graph.old (member_dom _ _)).range
      rw [one_eq];exact (Graph.old (member_dom _ _)).range
    | succ i =>
      change j ≤ 0 at hj
      change Range (exbOT.step (OmegaTower.sub n i) j)
      rw [show j = 0 by omega,OmegaTower.first_term];exact (Joined.omega_graph _ _).range
  exact (read_le _ _).mp (((source_reach _ _).mp (.single (Input.rel ⟨n,i,j⟩))).trans
    ((read_lt _ _).mpr (Input.lt ⟨n,i,j⟩))).le

#print axioms fresh_iff
end Deeper
end Ytosk.Inverse.Index.NextLayer

