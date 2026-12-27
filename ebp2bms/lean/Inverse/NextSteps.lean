import Inverse.LinkFirst

/-! # The next layer in each interval between converted towers -/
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

def lower (X : exbE0.State) (n : Nat) := Extension.output _ (member_dom X n)

theorem mid (hd : Term.dom X.1 = Term.tw) (n i : Nat) :
    readTerm (member X n).1 < readTerm (exbOT.step (member X (n+1)) i).1 := by
  rw [Band.actual hd,show readTerm (member X n).1 = _ from step_value (next X) X rfl _]
  exact (mid_lt ((read_lt _ _).mpr (Term.fs_lt (by rw [hd];exact Term.numeral_lt_tw _))) n).1

theorem linked_order (h : LinkCell.Linked X.1) (n : Nat) :
    StrictMono (fun i => rank (trio.step (Band.state X n) (i+1))) := by
  intro i j hij
  have hl := Nat.succ_lt_succ hij
  refine lt_of_le_of_ne (BMRank.le (expansion_reach _ hl.le)) ?_
  intro he
  have ht := congrArg (fun D : trio.State => evaluate D.1) (Common.injective he)
  change evaluate (expand _ (i+1)) = evaluate (expand _ (j+1)) at ht
  rw [h.value,h.value] at ht
  exact ((h.aligned n).inc hl).ne ht

theorem image_order (h : LinkCell.Linked X.1) (n : Nat) :
    StrictMono (fun i => rank (LinkFirst.image h n i)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero => exact LinkFirst.upper h n
  | succ i => exact linked_order h n (Nat.lt_succ_self i)

inductive Point : exbE0.State → Nat → exbOT.State → trio.State → Prop
  | succ (X : exbE0.State) (n i : Nat) : Point (next X) n
      (exbOT.step (member (next X) (n+1)) i) (SuccTower.child X n i)
  | inner {X : exbE0.State} {n : Nat} {D : trio.State} (h : Band.Inside X) (i : Nat)
      (hh : Hit (exbOT.step (member X (n+1)) i) D) : Point X n (exbOT.step (member X (n+1)) i) D
  | link {X : exbE0.State} (h : LinkCell.Linked X.1) (n i : Nat) :
      Point X n (exbOT.step (member X (n+1)) i) (LinkFirst.image h n i)

namespace Point

theorem ne (h : Point X n a D) : X.1 ≠ .nil := by
  cases h with
  | succ Y => exact SuccTower.base_gt Y
  | inner h => exact h.nonzero
  | link h => exact h.info.1

theorem val (h : Point X n a D) : Val D.1 (readTerm a.1) := by
  cases h with
  | succ => exact SuccTower.child_val _ _ _
  | inner _ _ hh => exact hh.sound
  | link h n i =>
    exact LinkFirst.image_val h n i

theorem rel (h : Point X n a D) : exbOT.Rel a (member X (n+1)) := by
  cases h <;> exact ⟨LinkCell.Aligned.ne,_,rfl⟩

theorem above (h : Point X n a D) :
    readTerm (member X n).1 < readTerm a.1 ∧ rank (lower X n) < rank D := by
  cases h with
  | succ Y n i => exact (SuccTower.Input.mk Y n i).above
  | inner h i hh =>
    have hl := mid h.dom n i
    exact ⟨hl,Peel.lex.mpr ((Extension.member_hit _ _).mono hh hl)⟩
  | link h n i => exact ⟨mid h.info.2.1 _ _,(LinkFirst.lower h n).trans_le ((image_order h n).monotone (Nat.zero_le i))⟩

theorem below (h : Point X n a D) :
    readTerm a.1 < readTerm (member X (n+1)).1 ∧ rank D < rank (Band.state X n) := by
  have ht := (source_reach _ _).mp (.single h.rel)
  refine ⟨ht,?_⟩
  cases h with
  | succ Y n i => exact (SuccTower.Input.mk Y n i).below.2
  | inner _ _ hh => exact Peel.lex.mpr (hh.mono (Extension.member_hit _ _) ht)
  | link h n i =>
    cases i with
    | zero => exact (LinkFirst.upper h n).trans (BMRank.decrease ⟨LinkCell.Aligned.nonempty,1,rfl⟩)
    | succ i => exact BMRank.decrease ⟨LinkCell.Aligned.nonempty,i+1,rfl⟩



theorem before (h : Point X n a D) (hb : Extension.Domain b) (hl : b.1 < (member X (n+1)).1) :
    readTerm b.1 < readTerm a.1 ∧ rank (Extension.output _ hb) < rank D := by
  have hu := Extension.prev_bound X n hb hl
  refine ⟨((read_le _ _).mpr hu).trans_lt h.above.1,lt_of_le_of_lt ?_ h.above.2⟩
  rcases Term.le_iff_lt_or_eq.mp hu with hu|hu
  · exact (Extension.strict _ _ hu).le
  obtain rfl : b = member X n := Subtype.ext hu
  exact le_rfl

theorem fresh (h : Point X n a D) : ¬Extension.Domain a :=
  fun ha => lt_irrefl _ (h.before ha ((read_lt _ _).mp h.below.1)).1

theorem two_cases (h : Band.Inside X) (g : LinkCell.Linked X.1) : False := by
  have he := Band.inside_iff.mp h
  rw [show _ = Term.t1 from g] at he;contradiction

theorem not_next (hd : Term.dom X.1 = Term.tw) (he : X = next Y) : False := by
  rw [he,show Term.dom (next Y).1 = Term.t1 from dom_addT_t1 _] at hd;contradiction

theorem same (h : Point X n a D) (g : Point Y n b E) (e : X = Y) :
    rank D < rank E ↔ readTerm a.1 < readTerm b.1 := by
  cases h with
  | succ X n i =>
    cases g with
    | succ Y _ j =>
      exact SuccTower.Input.order ⟨X,n,i⟩ ⟨Y,n,j⟩
    | inner h => exact (not_next h.dom e.symm).elim
    | link h => exact (not_next h.info.2.1 e.symm).elim
  | inner h _ hh =>
    cases g with
    | succ => exact (not_next h.dom e).elim
    | inner _ _ hg => exact Peel.lex.trans (hh.lex hg)
    | link g => subst Y;exact (two_cases h g).elim
  | link h n i =>
    cases g with
    | succ => exact (not_next h.info.2.1 e).elim
    | inner g => subst Y;exact (two_cases g h).elim
    | link g _ j =>
      subst Y
      exact (image_order h n).lt_iff_lt.trans (h.aligned n).inc.lt_iff_lt.symm

theorem order (h : Point X n a D) (g : Point Y m b E) :
    rank D < rank E ↔ readTerm a.1 < readTerm b.1 := by
  rcases Term.lt_trichotomy (member X (n+1)).1 (member Y (m+1)).1 with he|he|he
  · have hh := g.before (member_dom _ _) he
    exact iff_of_true (h.below.2.trans hh.2) (h.below.1.trans hh.1)
  · rw [Extension.member_eq,Extension.member_eq] at he
    have ht := (Term.cons.inj he).2.1
    have hl := congrArg Extension.depth ht
    rw [Extension.depth_eq,Extension.depth_eq] at hl
    obtain rfl : n = m := by omega
    rw [TrioSucc.towerT,TrioSucc.towerT] at ht
    exact h.same g (Subtype.ext (Term.cons.inj ht).1)
  have hh := h.before (member_dom _ _) he
  exact iff_of_false (g.below.2.trans hh.2).not_gt (g.below.1.trans hh.1).not_gt

#print axioms order
#print axioms val
end Point
end Ytosk.Inverse.Index.NextLayer

