import Inverse.OmegaBundleConvert

/-! # Gaps between the images of successive third steps -/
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


theorem classify (h : Admits a) :
    Range a ∨ readTerm a.1 ≤ ceiling ∨ ∃ v : Input, v.term = a := by
  rcases h with h|h|⟨b,hb,hl,hr⟩
  · exact .inl h
  · exact .inr (.inl h)
  obtain ⟨D,g⟩ := range_iff.mp hb
  cases g with
  | base g =>
    rcases g.range with hd|hh
    · exact .inl (.inr (.inr ⟨_,hd,hr⟩))
    exact .inl (.inl (((source_reach _ _).mp (.single hr)).trans (below_first.mp hh)))
  | @point X n _ _ p =>
    by_cases h : readTerm b.1 ≤ ceiling
    · exact .inr (.inl (((source_reach _ _).mp (.single hr)).le.trans h))
    have hu := (Joined.cutoff p).mpr
      ((Joined.gap (.point p)).resolve_left (fun e => h (e.trans Joined.left_lt.le)))
    have ht := (read_le _ _).mpr (Joined.threshold p hl)
    rcases hu with hu|⟨he,hn⟩
    · exact (ht.not_gt ((read_lt _ _).mpr hu)).elim
    obtain rfl : X = omegaIndex := Subtype.ext he
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨_,i,rfl⟩ := p.rel
    obtain ⟨_,j,rfl⟩ := hr
    exact .inr (.inr ⟨⟨n,i,j⟩,rfl⟩)

def earlier (n : Nat) : Nat → exbOT.State
  | 0 => member omegaIndex (n+1)
  | i+1 => exbOT.step (source (n+1)) i

def parent (n i : Nat) := exbOT.step (source (n+1)) i

theorem earlier_range (n i : Nat) : Range (earlier n i) := by
  cases i with
  | zero => exact (Graph.old (member_dom _ _)).range
  | succ i => exact (Joined.omega_graph _ _).range

theorem predecessor (h : Range a) (hl : readTerm a.1 < readTerm (parent n i).1) :
    readTerm a.1 ≤ readTerm (earlier n i).1 := by
  have hu := (source_reach _ _).mp (show TransGen exbOT.Rel (parent n i) (source (n+1))
    from .single ⟨LinkCell.Aligned.ne,i,rfl⟩)
  have hm (j : Nat) : readTerm (member omegaIndex (n+1)).1 < readTerm (parent n j).1 :=
    mid (X:=omegaIndex) (by decide) (n+1) j
  by_cases hh : readTerm (member omegaIndex (n+1)).1 < readTerm a.1
  · obtain ⟨D,g⟩ := range_iff.mp h
    obtain ⟨_,j,rfl⟩ := interval g (by decide : omegaIndex.1 ≠ .nil) hh (hl.trans hu)
    have ht : j < i := (OmegaTower.strict (n+1)).lt_iff_lt.mp hl
    cases i with
    | zero => omega
    | succ i => exact (OmegaTower.strict (n+1)).monotone (Nat.le_of_lt_succ ht)
  have he := le_of_not_gt hh
  cases i with
  | zero => exact he
  | succ i => exact he.trans (hm i).le

theorem inc (n i : Nat) : StrictMono (fun j => readTerm (exbOT.step (parent n i) j).1) := by
  apply strictMono_nat_of_lt_succ
  intro j
  cases i with
  | zero =>
    change readTerm (exbOT.step (origin n) j).1 < readTerm (exbOT.step (origin n) (j+1)).1
    rw [OmegaTower.Bundle.actual,OmegaTower.Bundle.actual]
    exact OmegaTower.Bundle.tag_mono _ (Nat.lt_succ_self j)
  | succ i =>
    have h := OmegaTower.between n i j
    exact h.1.trans h.2

theorem one_eq (n : Nat) : exbOT.step (origin n) 1 = member omegaIndex (n+1) := by
  apply Subtype.ext;apply read_inj
  rw [OmegaTower.Bundle.actual,member,step_value (next omegaIndex) omegaIndex rfl]
  have hh (m : Nat) : tower wT Lift.W m = tower wT z (m+1) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [tower,ih];rfl
  exact congrArg (fun x => psi z x z) (hh (n+1))

theorem Input.boundary (v : Input) :
    Range v.term ∨ readTerm (earlier v.level v.index).1 < readTerm v.term.1 := by
  rcases v with ⟨n,_|i,j⟩
  · match j with
    | 0 =>
      left;change Range (exbOT.step (origin n) 0)
      rw [OmegaTower.Bundle.source_zero];exact (Graph.old (member_dom _ _)).range
    | 1 =>
      left;change Range (exbOT.step (origin n) 1)
      rw [one_eq];exact (Graph.old (member_dom _ _)).range
    | j+2 =>
      right;change readTerm (member omegaIndex (n+1)).1 < _
      rw [← one_eq];exact inc n 0 (by omega : 1 < j+2)
  cases j with
  | zero =>
    left;change Range (exbOT.step (OmegaTower.sub n i) 0)
    rw [OmegaTower.first_term];exact (Joined.omega_graph _ _).range
  | succ j =>
    right;change readTerm (exbOT.step (source (n+1)) i).1 < _
    rw [← OmegaTower.first_term];exact inc n (i+1) (Nat.succ_pos j)

theorem inside (h : Admits a) (hc : ceiling < readTerm a.1)
    (hl : readTerm (earlier n i).1 < readTerm a.1)
    (hu : readTerm a.1 < readTerm (parent n i).1) : exbOT.Rel a (parent n i) := by
  have hn : ¬ Range a := fun ha => hl.not_ge (predecessor ha hu)
  obtain ⟨v,rfl⟩ := ((classify h).resolve_left hn).resolve_left hc.not_ge
  have h1 := (source_reach _ _).mp (.single v.rel)
  have h2 := v.boundary.resolve_left hn
  rcases lt_trichotomy (readTerm v.parent.1) (readTerm (parent n i).1) with h|h|h
  · exact ((h1.trans_le (predecessor v.graph.range h)).not_gt hl).elim
  · rw [← show v.parent = parent n i from Subtype.ext (read_inj h)];exact v.rel
  exact (h2.not_gt (hu.trans_le (predecessor (n:=v.level) (i:=v.index) (Joined.omega_graph (n+1) i).range h))).elim


def Supported (a : exbOT.State) :=
  Domain a ∨ readTerm a.1 ≤ ceiling ∨ Range a ∧ a.1 ≤ Joined.bound.1

def Isolated (a : exbOT.State) :=
  ∃ b, Admits b ∧ readTerm b.1 < readTerm a.1 ∧
    ∀ c, Admits c → readTerm c.1 < readTerm a.1 → readTerm c.1 ≤ readTerm b.1

def edge : exbOT.State := ⟨writeTerm ceiling,(read_ot _).mp (by rw [read_write];decide),by decide⟩
theorem edge_val : readTerm edge.1 = ceiling := read_write _
theorem edge_in : Admits edge := .inr (.inl edge_val.le)

theorem isolate (ha : Admits a) (hn : ¬ Supported a) : Isolated a := by
  have hc : ceiling < readTerm a.1 := lt_of_not_ge (fun h => hn (.inr (.inl h)))
  by_cases hr : Range a
  · have ht : readTerm Joined.bound.1 < readTerm a.1 :=
      lt_of_not_ge (fun h => hn (.inr (.inr ⟨hr,(read_le _ _).mp h⟩)))
    obtain ⟨D,g⟩ := range_iff.mp hr
    cases g with
    | base g =>
      rcases g.range with hd|hl
      · exact (hn (.inl hd)).elim
      exact (hc.not_ge ((below_first.mp hl).le.trans (first_lt.trans (by decide : Fan.ceiling ≤ ceiling)))).elim
    | point p =>
      obtain ⟨b,E,hb,h1,h2⟩ := p.prev
      have hu := h2 _ _ (Graph.old (Extension.source (next omegaIndex))) ht
      refine ⟨_,.inl hb.range,h1,?_⟩
      intro c h hl
      rcases classify h with h|h|⟨v,rfl⟩
      · obtain ⟨C,g⟩ := range_iff.mp h;exact h2 _ _ g hl
      · exact h.trans (limit.le.trans hu)
      exact (((source_reach _ _).mp (.single v.rel)).trans ((read_lt _ _).mpr v.lt)).le.trans hu
  obtain ⟨v,rfl⟩ := ((classify ha).resolve_left hr).resolve_left hc.not_ge
  have hh := v.boundary.resolve_left hr
  have hp := (source_reach _ _).mp (.single v.rel)
  rcases v with ⟨n,i,j⟩
  change readTerm (earlier n i).1 < readTerm (exbOT.step (parent n i) j).1 at hh
  have hmax (b c : exbOT.State) (hb : Admits b) (hu : Admits c)
      (hl : readTerm b.1 < readTerm (exbOT.step (parent n i) j).1) (hl' : readTerm c.1 < readTerm (exbOT.step (parent n i) j).1) :
      ∃ d, Admits d ∧ readTerm d.1 < readTerm (exbOT.step (parent n i) j).1 ∧
        readTerm b.1 ≤ readTerm d.1 ∧ readTerm c.1 ≤ readTerm d.1 := by
    rcases le_total (readTerm b.1) (readTerm c.1) with h|h
    · exact ⟨_,hu,hl',h,le_rfl⟩
    exact ⟨_,hb,hl,le_rfl,h⟩
  obtain ⟨b,hb,h1,h2,h3⟩ := hmax edge (earlier n i) edge_in (.inl (earlier_range _ _))
    (edge_val.trans_lt hc) hh
  have h4 : ceiling ≤ readTerm b.1 := edge_val.symm.trans_le h2
  obtain ⟨d,hd,hd',hy,hz⟩ : ∃ d, Admits d ∧ readTerm d.1 < readTerm (exbOT.step (parent n i) j).1 ∧
      readTerm b.1 ≤ readTerm d.1 ∧
      ∀ k < j, readTerm (exbOT.step (parent n i) k).1 ≤ readTerm d.1 := by
    cases j with
    | zero => exact ⟨_,hb,h1,le_rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ j =>
      obtain ⟨d,hd,h1,h2,h3⟩ := hmax b _ hb (Input.pair ⟨n,i,j⟩).admits h1
        (inc n i (Nat.lt_succ_self j))
      exact ⟨d,hd,h1,h2,fun k h => ((inc n i).monotone (Nat.le_of_lt_succ h)).trans h3⟩
  refine ⟨_,hd,hd',?_⟩
  intro c hc' hl
  by_contra! hg
  have hx := hy.trans_lt hg
  obtain ⟨_,k,rfl⟩ := inside hc' (h4.trans_lt hx) (h3.trans_lt hx) (hl.trans hp)
  exact hg.not_ge (hz k ((inc n i).lt_iff_lt.mp hl))

#print axioms isolate


theorem nonsucc (ha : Admits a) (hn : ¬ Supported a) (x : T) : readTerm a.1 ≠ Ytosk.succ x := by
  rcases classify ha with h|h|⟨v,rfl⟩
  · obtain ⟨D,hg⟩ := range_iff.mp h
    cases hg with
    | point p => exact p.limit x
    | base g =>
      rcases g.range with hd|hl
      · exact (hn (.inl hd)).elim
      exact (hn (.inr (.inl ((below_first.mp hl).le.trans (first_lt.trans (by decide : Fan.ceiling ≤ ceiling)))))).elim
  · exact (hn (.inr (.inl h))).elim
  have he : ∃ y, readTerm v.term.1 = psi z (psi wT y z) z := by
    rcases v with ⟨n,_|i,j⟩
    · change ∃ y, readTerm (exbOT.step (origin n) j).1 = _
      rw [OmegaTower.Bundle.actual];exact ⟨_,rfl⟩
    change ∃ y, readTerm (exbOT.step (OmegaTower.sub n i) j).1 = _
    rw [OmegaTower.actual];exact ⟨_,rfl⟩
  obtain ⟨y,hy⟩ := he
  rw [hy]
  cases x with
  | z => intro h;cases h
  | psi d e f =>
    intro hh
    have he : z = Ytosk.succ f := (T.psi.inj hh).2.2
    cases f <;> contradiction

theorem escapes (ha : Admits a) (hn : ¬ Supported a) : ∃ b, exbOT.Rel b a ∧ ¬ Admits b := by
  obtain ⟨b,_,hl,hu⟩ := isolate ha hn
  let x := readTerm b.1
  have hh : Term.OT (writeTerm (Ytosk.succ x)) := (read_ot _).mp (by
    rw [read_write];exact isOT_succ ((read_ot _).mpr b.2.1))
  have ht : writeTerm (Ytosk.succ x) < a.1 := by
    rw [← read_lt,read_write]
    exact lt_of_le_of_ne (succ_le_of_lt hl) (nonsucc ha hn x).symm
  have he : a.1 ≠ .nil := by
    intro e
    rw [e] at hl
    exact (z_le _).not_gt hl
  obtain ⟨i,hi⟩ := Term.exbOT_exists_le_step a he hh ht
  refine ⟨_,⟨he,i,rfl⟩,fun hd => ?_⟩
  have hb := hu _ hd ((source_reach _ _).mp (.single ⟨he,i,rfl⟩))
  have h : readTerm (writeTerm (Ytosk.succ x)) ≤ x := ((read_le _ _).mpr hi).trans hb
  rw [read_write] at h
  exact (lt_succ_self x).not_ge h

theorem Supported.children (h : Supported a) (hr : exbOT.Rel b a) : Admits b := by
  rcases h with h|h|⟨h,hl⟩
  · exact .inl (.inr (.inr ⟨_,h,hr⟩))
  · exact .inr (.inl (((source_reach _ _).mp (.single hr)).le.trans h))
  exact .inr (.inr ⟨_,h,hl,hr⟩)

theorem closed_iff (ha : Admits a) : (∀ b, exbOT.Rel b a → Admits b) ↔ Supported a := by
  refine ⟨?_,fun h _ hr => h.children hr⟩
  intro h
  by_contra hn
  obtain ⟨b,hr,hu⟩ := escapes ha hn
  exact hu (h _ hr)

#print axioms closed_iff
end Deeper
end Ytosk.Inverse.Index.NextLayer

