import Inverse.OmegaBundleDecode

/-! # An executable third step below A(omega+1), retaining every earlier output -/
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


def Admits (a : exbOT.State) :=
  Range a ∨ readTerm a.1 ≤ ceiling ∨ ∃ b, Range b ∧ b.1 ≤ Joined.bound.1 ∧ exbOT.Rel a b

def Pair (a : exbOT.State) (D : trio.State) :=
  Graph a D ∨ (Admits a ∧ a.1 ≤ Joined.bound.1 ∧ Hit a D)

def convert? (t : Term) : Option Mat :=
  (NextLayer.convert? t).or ((extra? t).or (segment.run? t))

theorem extends_old (h : NextLayer.convert? α = some M) : convert? α = some M := by
  rw [convert?,h];rfl

theorem limit : ceiling < readTerm Joined.bound.1 := by decide

theorem Pair.admits (h : Pair a D) : Admits a := h.elim (fun g => .inl g.range) (·.1)
theorem Pair.val (h : Pair a D) : Val D.1 (readTerm a.1) := h.elim Graph.val (fun g => g.2.2.sound)
theorem Pair.hit (h : Pair a D) (hl : a.1 ≤ Joined.bound.1) : Hit a D :=
  h.elim (fun g => (Joined.closed g hl).1) (·.2.2)
theorem Pair.unique (h : Pair a D) (g : Pair a E) : D = E := by
  by_cases hl : a.1 ≤ Joined.bound.1
  · exact (h.hit hl).unique (g.hit hl)
  exact (h.resolve_right (fun e => hl e.2.1)).unique (g.resolve_right (fun e => hl e.2.1))

theorem lower (h : readTerm a.1 ≤ ceiling) : a.1 ≤ Joined.bound.1 :=
  (read_le _ _).mp (h.trans limit.le)

theorem Input.pair (v : Input) : Pair v.term v.out :=
  .inr ⟨.inr (.inr ⟨_,v.graph.range,Term.le_iff_lt_or_eq.mpr (.inl v.lt),v.rel⟩),
    (read_le _ _).mp (((source_reach _ _).mp (.single v.rel)).trans ((read_lt _ _).mpr v.lt)).le,v.hit⟩

theorem sound (he : convert? α = some M) : ∃ a D, Pair a D ∧ a.1 = α ∧ D.1 = M := by
  rw [convert?] at he
  cases hv : NextLayer.convert? α with
  | some P =>
    rw [hv] at he
    obtain ⟨a,D,h,ht,hm⟩ := NextLayer.convert_iff.mp hv
    exact ⟨_,_,.inl h,ht,hm.trans (Option.some.inj he)⟩
  | none =>
    rw [hv] at he
    cases hu : extra? α with
    | some P =>
      obtain ⟨v,hv,hm⟩ := extra_sound hu
      rw [hu] at he
      exact ⟨_,_,v.pair,hv,hm.trans (Option.some.inj he)⟩
    | none =>
      rw [hu] at he
      change segment.run? α = some M at he
      rw [Cut.run?] at he
      split at he
      · rename_i h
        let a : exbOT.State := ⟨α,h.1,h.2.1⟩
        have hl := (Grove.Diagonal.domain a).mp h.2.2
        exact ⟨a,_,.inr ⟨.inr (.inl hl),lower hl,Grove.Diagonal.endpoint.hit ⟨a,h.2.2⟩⟩,
          rfl,Option.some.inj he⟩
      contradiction

theorem old (ha : Range a) : (convert? a.1).isSome = true := by
  obtain ⟨_,g⟩ := range_iff.mp ha
  rw [extends_old g.convert];rfl

theorem small (ha : readTerm a.1 ≤ ceiling) : (convert? a.1).isSome = true := by
  let t : segment.terms.State := ⟨a,(Grove.Diagonal.domain a).mpr ha⟩
  have he : segment.run? a.1 = some (segment.convert t).1.1 := segment.run_spec t
  rw [convert?,he]
  cases NextLayer.convert? a.1 <;> cases extra? a.1 <;> rfl

theorem third (v : Input) : (convert? v.term.1).isSome = true := by
  rcases v.accepted with h|h
  · exact old h
  rw [convert?,h];cases NextLayer.convert? v.term.1 <;> rfl

theorem step (hb : Range b) (hl : b.1 ≤ Joined.bound.1) (hr : exbOT.Rel a b) :
    (convert? a.1).isSome = true := by
  obtain ⟨D,g⟩ := range_iff.mp hb
  have below (h : readTerm b.1 ≤ ceiling) : (convert? a.1).isSome = true :=
    small (((source_reach _ _).mp (.single hr)).le.trans h)
  cases g with
  | base g =>
    rcases g.range with hd|hh
    · exact old (.inr (.inr ⟨_,hd,hr⟩))
    exact old (.inl (((source_reach _ _).mp (.single hr)).trans (below_first.mp hh)))
  | @point X n _ _ p =>
    by_cases h : readTerm b.1 ≤ ceiling
    · exact below h
    have hu := (Joined.cutoff p).mpr
      ((Joined.gap (.point p)).resolve_left (fun e => h (e.trans Joined.left_lt.le)))
    have ht := (read_le _ _).mpr (Joined.threshold p hl)
    rcases hu with hu|⟨he,hn⟩
    · exact (ht.not_gt ((read_lt _ _).mpr hu)).elim
    obtain rfl : X = omegaIndex := Subtype.ext he
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨_,i,rfl⟩ := p.rel
    obtain ⟨_,j,rfl⟩ := hr
    exact third ⟨n,i,j⟩

theorem accepted (ha : Admits a) : (convert? a.1).isSome = true := by
  rcases ha with h|h|⟨_,hb,hl,hr⟩
  · exact old h
  · exact small h
  exact step hb hl hr

theorem spec : convert? a.1 = some D.1 ↔ Pair a D := by
  constructor
  · intro he
    obtain ⟨b,E,h,ht,hm⟩ := sound he
    obtain rfl : b = a := Subtype.ext ht
    obtain rfl : E = D := Subtype.ext hm
    exact h
  intro h
  obtain ⟨M,he⟩ := Option.isSome_iff_exists.mp (accepted h.admits)
  obtain ⟨b,E,g,ht,hm⟩ := sound he
  obtain rfl : b = a := Subtype.ext ht
  rw [h.unique g,hm,he]

theorem accepted_iff : (convert? α).isSome = true ↔ ∃ a, Admits a ∧ a.1 = α := by
  constructor
  · intro h
    obtain ⟨M,he⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨a,D,g,ht,_⟩ := sound he
    exact ⟨_,g.admits,ht⟩
  rintro ⟨a,ha,rfl⟩;exact accepted ha

#print axioms accepted_iff
#print axioms spec


theorem reach_bound (h : Pair a D) :
    (rank D < rank (Extension.output _ (Extension.source (next omegaIndex))) ↔
      readTerm a.1 < readTerm Joined.bound.1) ∧
    (rank (Extension.output _ (Extension.source (next omegaIndex))) < rank D ↔
      readTerm Joined.bound.1 < readTerm a.1) := by
  have g : Graph Joined.bound (Extension.output _ (Extension.source (next omegaIndex))) := .old _
  rcases h with h|⟨_,_,h⟩
  · exact ⟨h.order g,g.order h⟩
  have hh := Extension.original_hit (next omegaIndex)
  exact ⟨Peel.lex.trans (h.lex hh),Peel.lex.trans (hh.lex h)⟩

theorem Pair.order (h : Pair a D) (g : Pair b E) :
    rank D < rank E ↔ readTerm a.1 < readTerm b.1 := by
  by_cases ha : a.1 ≤ Joined.bound.1
  · by_cases hb : b.1 ≤ Joined.bound.1
    · exact Peel.lex.trans ((h.hit ha).lex (g.hit hb))
    have ht := (read_le _ _).mpr ha
    have hu := lt_of_not_ge (mt (read_le _ _).mp hb)
    exact iff_of_true (lt_of_le_of_lt (le_of_not_gt (mt (reach_bound h).2.mp ht.not_gt))
      ((reach_bound g).2.mpr hu)) (ht.trans_lt hu)
  by_cases hb : b.1 ≤ Joined.bound.1
  · have ht := (read_le _ _).mpr hb
    have hu := lt_of_not_ge (mt (read_le _ _).mp ha)
    have hh := (reach_bound h).2.mpr hu
    exact iff_of_false (fun e => ht.not_gt ((reach_bound g).2.mp (hh.trans e))) (ht.trans_lt hu).not_gt
  exact (h.resolve_right (fun e => ha e.2.1)).order (g.resolve_right (fun e => hb e.2.1))

theorem Pair.reach (h : Pair a D) (g : Pair b E) :
    TransGen (bmsAllL 2).Rel (embed D) (embed E) ↔ TransGen exbOT.Rel a b := by
  rw [Extension.raw_reach,h.order g,source_reach]

theorem Pair.compare_rank (h : Pair a D) (g : Pair b E) :
    Rewrite.rank (bmsAllL_wf 2) (embed D) < Rewrite.rank (bmsAllL_wf 2) (embed E) ↔
    Rewrite.rank Term.exbOT_wf a < Rewrite.rank Term.exbOT_wf b := by
  rw [embed,embed,← bm4_rank,← bm4_rank,Rewrite.rank_def Term.exbOT_wf,Rewrite.rank_def Term.exbOT_wf,
    Term.rank_exbOT_eq_val,Term.rank_exbOT_eq_val]
  exact ((h.order g).trans (read_lt _ _)).trans ⟨Term.val_lt_val a.2.1 b.2.1,Term.lt_of_val_lt_OT a.2.1 b.2.1⟩

theorem cofinal_at (h : Graph a D) (hl : a.1 ≤ Joined.bound.1) {C : (bmsAllL 2).State}
    (hr : (bmsAllL 2).Rel C (embed D)) :
    ∃ b, exbOT.Rel b a ∧ ∃ E : trio.State, convert? b.1 = some E.1 ∧
      ReflTransGen (bmsAllL 2).Rel C (embed E) := by
  obtain ⟨hh,hc⟩ := Joined.closed h hl
  obtain ⟨b,hb,E,he,hu⟩ := hc.raw_cofinal hh hr
  have ht := ((source_reach _ _).mp (.single hb)).le.trans ((read_le _ _).mpr hl)
  exact ⟨_,hb,E,spec.mpr (.inr ⟨.inr (.inr ⟨_,h.range,hl,hb⟩),(read_le _ _).mp ht,he⟩),hu⟩

theorem third_step (h : Graph a D) (hl : a.1 ≤ Joined.bound.1) (hb : exbOT.Rel b a) :
    ∃ E : trio.State, convert? b.1 = some E.1 ∧ TransGen (bmsAllL 2).Rel (embed E) (embed D) := by
  obtain ⟨E,he,hr⟩ := Joined.third h hl hb
  have ht := ((source_reach _ _).mp (.single hb)).le.trans ((read_le _ _).mpr hl)
  exact ⟨E,spec.mpr (.inr ⟨.inr (.inr ⟨_,h.range,hl,hb⟩),(read_le _ _).mp ht,he⟩),hr⟩

#print axioms Pair.reach
#print axioms Pair.compare_rank
#print axioms cofinal_at
#print axioms third_step
end Deeper
end Ytosk.Inverse.Index.NextLayer

