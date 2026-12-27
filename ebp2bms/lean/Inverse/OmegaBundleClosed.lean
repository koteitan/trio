import Inverse.OmegaBundleSearch

/-! # Both closure conditions throughout the second domain up to A(omega+1) -/
namespace Ytosk.Inverse.Index.NextLayer
open T Forest Locate Relation
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open BMRank (rank value Correct)
variable {a b : exbOT.State} {D E : trio.State} {X : exbE0.State} {n i j : Nat}
open Extension (member member_dom next Domain zero omegaIndex)
open Googology.Goals
namespace Joined
open Grove.Diagonal (roof ceiling segment)
open OmegaTower (source child)
def bound := trioSource (next omegaIndex)

theorem certified (g : Graph a D) (ha : readTerm a.1 ≤ ceiling) :
    Hit a D ∧ Locate.Closed a D := by
  have hi : segment.Inside D := (inside_rank _ _).mpr ((sides g).mp ha)
  have he := Grove.Diagonal.endpoint
  refine ⟨(he.iff_run ((Grove.Diagonal.domain a).mpr ha)).mpr (overlap g ha),?_,?_⟩
  · intro b hb
    have hl := ((source_reach _ _).mp (.single hb)).le.trans ha
    exact ⟨_,he.hit ⟨b,(Grove.Diagonal.domain b).mpr hl⟩⟩
  intro E hr
  exact roundTrip_iff.mp (he.down ((ReflTransGen.single hr).trans hi))

theorem omega_graph (n i : Nat) : Graph (exbOT.step (source n) i) (child n i) := by
  have h : LinkCell.Linked omegaIndex.1 := by unfold LinkCell.Linked;decide
  have he : child n i = LinkFirst.image h n i := by
    cases i with
    | zero =>
      apply Subtype.ext
      change OmegaTower.cap n n 0 = LinkFirst.matrixAt omegaIndex n
      rw [LinkFirst.matrixAt,LinkFirst.suffix,show LinkFirst.appendix omegaIndex.1 0 = [] from rfl,
        List.append_nil,LinkFirst.stop,← List.append_assoc]
      change _ = OmegaTower.base n ++ [(2+n,0,0)]
      rw [Nat.add_comm 2 n];rfl
    | succ i =>
      rw [OmegaTower.child,LinkFirst.image,← OmegaTower.image]
      rfl
  rw [he];exact .point (.link h _ _)

theorem omega_closed (n i : Nat) :
    Hit (exbOT.step (source n) i) (child n i) ∧ Locate.Closed (exbOT.step (source n) i) (child n i) := by
  refine ⟨OmegaTower.child_hit n i,?_⟩
  cases n with
  | zero =>
    have hl := (source_reach _ _).mp (show TransGen exbOT.Rel (exbOT.step (source 0) i) (source 0)
      from .single ⟨LinkCell.Aligned.ne,i,rfl⟩)
    exact (certified (omega_graph _ _) (hl.trans left_lt).le).2
  | succ n =>
    cases i with
    | zero => exact OmegaTower.Bundle.closed n
    | succ i => rw [OmegaTower.child_eq];exact OmegaTower.sub_closed n i

theorem threshold (p : Point X n a D) (ha : a.1 ≤ bound.1) : X.1 ≤ Term.tw := by
  rcases Term.lt_trichotomy X.1 Term.tw with h|h|h
  · exact Term.le_iff_lt_or_eq.mpr (.inl h)
  · exact Term.le_iff_lt_or_eq.mpr (.inr h)
  have hn : readTerm bound.1 ≤ readTerm (member X n).1 := by
    rw [bound,← Extension.member_zero]
    rcases Term.lt_trichotomy (next omegaIndex).1 X.1 with ht|he|ht
    · exact ((read_lt _ _).mpr (Extension.term_cross _ _ ht _ _)).le
    · rw [show X = next omegaIndex from Subtype.ext he.symm]
      exact (levels _).monotone (Nat.zero_le _)
    have he : X.1 = (next omegaIndex).1 := eq_addT_t1_of_between h (Term.le_iff_lt_or_eq.mpr (.inl ht))
    exact (Term.lt_irrefl _ (he ▸ ht)).elim
  exact ((hn.trans_lt p.above.1).not_ge ((read_le _ _).mpr ha)).elim

theorem closed (g : Graph a D) (ha : a.1 ≤ bound.1) : Hit a D ∧ Locate.Closed a D := by
  cases g with
  | base g =>
    rcases g.range with hd|hl
    · rw [g.hit.unique (Extension.search hd)]
      exact Extension.omega_segment hd ha
    exact certified (.base g) ((below_first.mp hl).le.trans
      (first_lt.trans (by decide : Fan.ceiling ≤ ceiling)))
  | @point X n _ _ p =>
    rcases Term.le_iff_lt_or_eq.mp (threshold p ha) with h|h
    · have ht := (read_lt _ _).mpr (Extension.term_cross X omegaIndex h (n+1) 1)
      exact certified (.point p) ((p.below.1.trans ht).trans left_lt).le
    obtain rfl : X = omegaIndex := Subtype.ext h
    obtain ⟨_,i,rfl⟩ := p.rel
    rw [(Graph.point p).unique (omega_graph n i)]
    exact omega_closed n i

#print axioms closed


theorem run (ha : Range a) (hl : a.1 ≤ bound.1) :
    Locate.run a.1 (budget (asGoal a).1.length) = convert? a.1 := by
  obtain ⟨D,g⟩ := range_iff.mp ha
  rw [g.goal,g.convert,show (embed D).1.length = D.1.length by simp [embed,asBms,toL]]
  exact Locate.run_iff.mp (closed g hl).1

theorem cofinal (ha : Range a) (hl : a.1 ≤ bound.1) {C : (bmsAllL 2).State}
    (hr : (bmsAllL 2).Rel C (asGoal a)) :
    ∃ b, exbOT.Rel b a ∧ ∃ E, Hit b E ∧ ReflTransGen (bmsAllL 2).Rel C (embed E) := by
  obtain ⟨D,g⟩ := range_iff.mp ha
  rw [g.goal] at hr
  exact (closed g hl).2.raw_cofinal (closed g hl).1 hr

theorem third (g : Graph a D) (ha : a.1 ≤ bound.1) (hb : exbOT.Rel b a) :
    ∃ E, Hit b E ∧ TransGen (bmsAllL 2).Rel (embed E) (embed D) :=
  (closed g ha).2.raw_step (closed g ha).1 hb

#print axioms run
#print axioms cofinal
#print axioms third
end Joined
end Ytosk.Inverse.Index.NextLayer

