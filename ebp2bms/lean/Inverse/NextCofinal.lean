import Inverse.NextGraph

/-! # Simultaneously cofinal pairs of children on the whole first layer -/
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

open Extension (Domain zero omegaIndex)
inductive Cases : exbOT.State → Prop
  | closed {a : exbOT.State} (ha : Domain a)
      (hc : Locate.Closed a (Extension.output _ ha))
      (hg : ∀ b E, exbOT.Rel b a → Hit b E → Graph b E) : Cases a
  | succ (X : exbE0.State) (n : Nat) : Cases (member (next X) (n+1))
  | link {X : exbE0.State} (h : LinkCell.Linked X.1) (n : Nat) : Cases (member X (n+1))

theorem classify (ha : Domain a) : Cases a := by
  have small (h : ∃ n, readTerm a.1 ≤ readTerm (member zero n).1) : Cases a := by
    obtain ⟨n,hn⟩ := h
    have hl := hn.trans_lt ((read_lt _ _).mpr (Extension.term_cross zero omegaIndex (by decide) n 1))
    refine .closed ha (Extension.closed_below ha (Term.le_iff_lt_or_eq.mpr (.inl ((read_lt _ _).mp hl)))) ?_
    intro b E hr hh
    exact .base ⟨hh,.inr ⟨n,((source_reach _ _).mp (.single hr)).le.trans hn⟩⟩
  have ht := ha
  rcases ht with ⟨n,rfl⟩|⟨Y,n,rfl⟩
  · exact small ⟨0,((read_lt _ _).mpr (Extension.num_member _ _ _)).le⟩
  cases n with
  | zero =>
    rw [Extension.member_zero]
    refine .closed _ (Extension.source_closed Y) ?_
    rintro _ _ ⟨_,i,rfl⟩ hh
    exact .base ⟨hh,.inl (Extension.step _ _)⟩
  | succ n =>
    by_cases hn : Y.1 = .nil
    · obtain rfl : Y = zero := Subtype.ext hn
      exact small ⟨n+1,le_rfl⟩
    rcases Term.dom_eq_one_or_tw _ Y.2.1 (Term.lt_trans Y.2.2 te0_lt_tW) hn with hd|hd
    · obtain ⟨Z,he,_⟩ := previous Y hd
      obtain rfl : Y = next Z := Subtype.ext he
      exact .succ Z n
    rcases Band.split_limit hd with h|h
    · exact .link h n
    refine .closed _ (h.closed n) ?_
    rintro _ _ ⟨_,i,rfl⟩ hh
    exact .point (.inner h i hh)

theorem all_steps (ha : Domain a) (hn : a.1 ≠ .nil) (i : Nat) :
    ∃ D, Graph (exbOT.step a i) D := by
  cases classify ha with
  | closed _ hc hg =>
    have hr : exbOT.Rel (exbOT.step a i) a := ⟨hn,i,rfl⟩
    obtain ⟨D,hh⟩ := hc.input _ hr
    exact ⟨D,hg _ _ hr hh⟩
  | succ => exact ⟨_,.point (.succ _ _ _)⟩
  | link h => exact ⟨_,.point (.link h _ _)⟩

theorem covers (ha : Domain a) (hr : exbOT.Rel b a) :
    ∃ c D, exbOT.Rel c a ∧ Graph c D ∧ ReflTransGen exbOT.Rel b c := by
  obtain ⟨hn,i,rfl⟩ := hr
  obtain ⟨D,hg⟩ := all_steps ha hn i
  exact ⟨_,D,⟨hn,i,rfl⟩,hg,.refl⟩

theorem cofinal (ha : Domain a) {C : (bmsAllL 2).State}
    (hr : (bmsAllL 2).Rel C (Extension.raw a ha)) :
    ∃ b D, exbOT.Rel b a ∧ Graph b D ∧ ReflTransGen (bmsAllL 2).Rel C (embed D) := by
  cases classify ha with
  | closed _ hc hg =>
    obtain ⟨b,hb,D,hh,hr⟩ := hc.raw_cofinal (Extension.search ha) hr
    exact ⟨b,D,hb,hg _ _ hb hh,hr⟩
  | succ X n =>
    obtain ⟨j,hj⟩ := SuccTower.child_cofinal X n C hr
    exact ⟨_,_,(Point.succ X n j).rel,.point (.succ X n j),hj.to_reflTransGen⟩
  | @link X h n =>
    obtain ⟨_,j,rfl⟩ := hr
    refine ⟨_,_,(Point.link h n (j+1)).rel,.point (.link h n (j+1)),?_⟩
    exact reflTransGen_iff_eq_or_transGen.mpr (.inl (expand_bridge (Band.state X n).2.1 j))

theorem both (ha : Domain a) (hb : exbOT.Rel b a) {C : (bmsAllL 2).State}
    (hc : (bmsAllL 2).Rel C (Extension.raw a ha)) :
    ∃ c E, exbOT.Rel c a ∧ Graph c E ∧ ReflTransGen exbOT.Rel b c ∧
      ReflTransGen (bmsAllL 2).Rel C (embed E) := by
  obtain ⟨u,D,hu,hd,hbu⟩ := covers ha hb
  obtain ⟨v,E,hv,he,hce⟩ := cofinal ha hc
  rcases lt_trichotomy (readTerm u.1) (readTerm v.1) with h|h|h
  · exact ⟨v,E,hv,he,hbu.trans ((source_reach _ _).mpr h).to_reflTransGen,hce⟩
  · obtain rfl : u = v := Subtype.ext (read_inj h)
    exact ⟨u,E,hv,he,hbu,hce⟩
  exact ⟨u,D,hu,hd,hbu,hce.trans ((he.reach hd).mpr ((source_reach _ _).mpr h)).to_reflTransGen⟩

#print axioms all_steps
#print axioms covers
#print axioms cofinal
#print axioms both
end Ytosk.Inverse.Index.NextLayer

