import Inverse.OmegaBundleCofinal

/-! # Rank preservation reduced to two explicit families -/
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


theorem Pair.correct (p : Pair a D) :
    Rewrite.rank (bmsAllL_wf 2) (embed D) = Rewrite.rank Term.exbOT_wf a ↔ Correct D := by
  have he := val_unique (evaluate_val D.2.1 D.2.2) p.val
  rw [embed,← bm4_rank,Rewrite.rank_def Term.exbOT_wf,Term.rank_exbOT_eq_val,
    Correct,he,value,write_read,and_iff_right ((read_ot _).mpr a.2.1)]
  rfl

theorem Pair.rank_step (p : Pair a D) (ha : Supported a)
    (ih : ∀ b E, exbOT.Rel b a → Pair b E → Correct E) : Correct D := by
  apply p.correct.mp
  have hh (b E) (hr : exbOT.Rel b a) (g : Pair b E) :=
    g.correct.mpr (ih _ _ hr g)
  simp only [Rewrite.rank_def] at *
  apply le_antisymm
  · rw [IsWellFounded.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨C,hc⟩
    obtain ⟨b,hr,E,g,hu⟩ := p.cofinal ha C hc
    apply Order.succ_le_of_lt
    have ht : IsWellFounded.rank (bmsAllL 2).Rel C ≤ IsWellFounded.rank (bmsAllL 2).Rel (embed E) := by
      rcases reflTransGen_iff_eq_or_transGen.mp hu with e|h
      · rw [e]
      exact (rank_lt_of_transGen h).le
    rw [hh b E hr g] at ht
    exact ht.trans_lt (IsWellFounded.rank_lt_of_rel hr)
  rw [IsWellFounded.rank_eq]
  apply Ordinal.iSup_le
  rintro ⟨b,hr⟩
  obtain ⟨E,g⟩ := admits_iff.mp (ha.children hr)
  rw [← hh b E hr g]
  exact Order.succ_le_of_lt (rank_lt_of_transGen ((g.reach p).mpr (.single hr)))

def AllRanks := ∀ a D, Pair a D → Correct D

theorem frontier : AllRanks ↔ ∀ a D, Pair a D → ¬ Supported a → Correct D := by
  refine ⟨fun h a D p _ => h a D p,?_⟩
  intro h a
  induction a using Term.exbOT_wf.induction with
  | h a ih =>
    intro D p
    by_cases ha : Supported a
    · exact p.rank_step ha (fun _ _ hr g => ih _ hr _ g)
    exact h _ _ p ha

theorem high (p : Point X n a D) (hx : Term.tw < X.1) : Joined.bound.1 < a.1 := by
  apply (read_lt _ _).mp
  apply lt_of_not_ge
  intro h
  have hh := Joined.threshold p ((read_le _ _).mp h)
  exact ((read_le _ _).mpr hh).not_gt ((read_lt _ _).mpr hx)

theorem not_domain (p : Point X n a D) : ¬ Domain a := by
  intro h
  exact p.above.1.not_ge ((read_le _ _).mpr
    (Extension.prev_bound X n h ((read_lt _ _).mp p.below.1)))

theorem high_unsupported (p : Point X n a D) (hx : Term.tw < X.1) : ¬ Supported a := by
  have hh := (read_lt _ _).mpr (high p hx)
  rintro (h|h|⟨_,h⟩)
  · exact not_domain p h
  · exact (limit.trans hh).not_ge h
  exact hh.not_ge ((read_le _ _).mpr h)

theorem rank_iff : AllRanks ↔
    (∀ X n a D, Point X n a D → Term.tw < X.1 → Correct D) ∧
    (∀ n i j : Nat, (if i = 0 then 1 else 0) < j → Correct (Input.out ⟨n,i,j⟩)) := by
  rw [frontier]
  constructor
  · intro h
    exact ⟨fun _ _ _ _ p hx => h _ _ (.inl (.point p)) (high_unsupported p hx),
      fun n i j hj => h _ _ (Input.pair ⟨n,i,j⟩) (fresh _ _ _ hj)⟩
  rintro ⟨hh,ht⟩ a D p hn
  rcases classify p.admits with h|h|⟨v,rfl⟩
  · obtain ⟨E,g⟩ := range_iff.mp h
    rw [p.unique (.inl g)]
    cases g with
    | base g =>
      rcases g.range with hd|hl
      · exact (hn (.inl hd)).elim
      exact (hn (.inr (.inl ((below_first.mp hl).le.trans (first_lt.trans (by decide : Fan.ceiling ≤ ceiling)))))).elim
    | @point X n _ _ g =>
      apply hh _ _ _ _ g
      rcases Term.lt_trichotomy Term.tw X.1 with h|he|h
      · exact h
      · obtain rfl : X = omegaIndex := Subtype.ext he.symm
        have hu : exbOT.Rel (member omegaIndex (n+1)) Joined.bound :=
          ⟨(by intro h;cases h),n+1,rfl⟩
        have ht := g.below.1.trans ((source_reach _ _).mp (.single hu))
        exact (hn (.inr (.inr ⟨‹Range a›,(read_le _ _).mp ht.le⟩))).elim
      have hl := g.below.1.trans ((read_lt _ _).mpr (Extension.term_cross X omegaIndex h (n+1) 1))
      exact (hn (.inr (.inl (hl.trans Joined.left_lt).le))).elim
  · exact (hn (.inr (.inl h))).elim
  rw [p.unique v.pair]
  rcases v with ⟨n,i,j⟩
  exact ht n i j (lt_of_not_ge (mt (fresh_iff n i j).mpr hn))

#print axioms Pair.rank_step
#print axioms rank_iff


theorem original (h : AllRanks) (X : exbE0.State) (hx : X.1 ≠ .nil) : TrioRankAt X :=
  (Extension.rank_positive X hx).mp ((Extension.rank_iff _).mpr
    (h _ _ (.inl (.old (Extension.source X)))))

#print axioms original
end Deeper
end Ytosk.Inverse.Index.NextLayer

