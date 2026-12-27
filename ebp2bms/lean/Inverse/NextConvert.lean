import Inverse.NextDecode

/-! # A single executable function for the next layer -/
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
open TrioStd TrioCofPsi
open TrioSucc (lastExp)
variable {α β : Term} {M : Mat}

def first := trioSource (next zero)

theorem first_lt : readTerm first.1 ≤ Fan.ceiling := by decide

theorem below_first : (∃ n, readTerm a.1 ≤ readTerm (member zero n).1) ↔
    readTerm a.1 < readTerm first.1 := by
  constructor
  · rintro ⟨n,hn⟩
    exact hn.trans_lt ((source_reach _ _).mp (.single ⟨by change first.1 ≠ .nil;decide,n,rfl⟩))
  intro hl
  obtain ⟨n,hn⟩ := Term.exbOT_exists_le_step first (by decide) a.2.1 ((read_lt _ _).mp hl)
  exact ⟨n,(read_le _ _).mpr hn⟩

def small? (t : Term) : Option Mat :=
  if readTerm t < readTerm first.1 then Fan.segment.run? t else none

theorem small_spec (h : readTerm a.1 < readTerm first.1) :
    ∃ D, Hit a D ∧ small? a.1 = some D.1 := by
  let c : Fan.segment.terms.State := ⟨a,(Fan.domain a).mpr (h.le.trans first_lt)⟩
  refine ⟨_,Locate.Fan.endpoint.hit c,?_⟩
  rw [small?,if_pos h];exact Fan.segment.run_spec c

def Sound (t : Term) (v : Option Mat) :=
  ∀ M, v = some M → ∃ a D, Graph a D ∧ a.1 = t ∧ D.1 = M

theorem small_sound (t : Term) : Sound t (small? t) := by
  intro M he
  have ht : readTerm t < readTerm first.1 := by
    by_contra h
    simp [small?,h] at he
  have hv := he
  rw [small?,if_pos ht,Cut.run?] at hv
  split at hv
  · rename_i h
    let a : exbOT.State := ⟨t,h.1,h.2.1⟩
    obtain ⟨D,hh,hd⟩ := small_spec (a := a) ht
    exact ⟨a,D,.base ⟨hh,.inr (below_first.mpr ht)⟩,rfl,Option.some.inj (hd.symm.trans he)⟩
  contradiction

theorem old_sound (t : Term) : Sound t (SuccTower.combined? t) := by
  intro M he
  obtain ⟨a,D,h,ht,hm⟩ := SuccTower.combined_iff.mp he
  exact ⟨_,_,.previous h,ht,hm⟩

theorem Sound.merge {v w : Option Mat} (h : Sound α v) (g : Sound α w) :
    Sound α (v.or w) := by
  cases v with
  | none => exact g
  | some => exact h

theorem Sound.agree {v w : Option Mat} (hs : Sound a.1 v) (h : Graph a D)
    (hw : w = some D.1) : v.or w = some D.1 := by
  cases v with
  | none => exact hw
  | some M =>
    obtain ⟨b,E,g,hb,rfl⟩ := hs M rfl
    obtain rfl : b = a := Subtype.ext hb
    rw [h.unique g];rfl

def convert? (t : Term) : Option Mat :=
  (SuccTower.combined? t).or ((limit? t).or (small? t))

theorem sound (t : Term) : Sound t (convert? t) :=
  (old_sound t).merge ((show Sound t (limit? t) from fun _ => limit_sound).merge (small_sound t))

theorem Graph.convert (h : Graph a D) : convert? a.1 = some D.1 := by
  have before (hg : SuccTower.Graph a D) : convert? a.1 = some D.1 := by
    rw [convert?,hg.convert];rfl
  have after (hg : limit? a.1 = some D.1) : convert? a.1 = some D.1 := by
    apply (old_sound a.1).agree h
    rw [hg];rfl
  cases h with
  | base h =>
    rcases h.range with ha|hl
    · rw [h.hit.unique (Extension.search ha)]
      exact (by rw [convert?,(SuccTower.Graph.old a ha).convert];rfl)
    obtain ⟨E,hh,he⟩ := small_spec (below_first.mp hl)
    rw [← h.hit.unique hh] at he
    exact (old_sound a.1).agree (.base h)
      ((show Sound a.1 (limit? a.1) from fun _ => limit_sound).agree (.base h) he)
  | point p =>
    cases p with
    | succ X n i => exact before (.step ⟨X,_,i⟩)
    | link h n i => exact after (decode_link h _ i)
    | inner h _ hh => exact after (decode_inner h hh)

theorem convert_iff : convert? α = some M ↔ ∃ a D, Graph a D ∧ a.1 = α ∧ D.1 = M := by
  refine ⟨sound _ _,?_⟩
  rintro ⟨a,D,h,rfl,rfl⟩
  exact h.convert

theorem convert_val (h : convert? α = some M) :
    Principal.standard M ∧ Val M (readTerm α) := by
  obtain ⟨a,D,g,rfl,rfl⟩ := convert_iff.mp h
  exact ⟨D.2,g.val⟩

theorem extends_first (h : Extension.convert? α = some M) : convert? α = some M := by
  obtain ⟨a,ha,rfl,rfl⟩ := Extension.convert_iff.mp h
  exact (Graph.old ha).convert

theorem step (h : Domain a) (hn : a.1 ≠ .nil) (i : Nat) :
    ∃ D : trio.State, convert? (exbOT.step a i).1 = some D.1 ∧
      TransGen (bmsAllL 2).Rel (embed D) (Extension.raw a h) := by
  obtain ⟨D,g⟩ := all_steps h hn i
  exact ⟨D,g.convert,(g.reach (.old h)).mpr (.single ⟨hn,i,rfl⟩)⟩

theorem cofinal_at (h : Domain a) {C : (bmsAllL 2).State}
    (hr : (bmsAllL 2).Rel C (Extension.raw a h)) :
    ∃ b, ∃ D : trio.State, exbOT.Rel b a ∧ convert? b.1 = some D.1 ∧
      ReflTransGen (bmsAllL 2).Rel C (embed D) := by
  obtain ⟨b,D,hb,hh,he⟩ := cofinal h hr
  exact ⟨_,_,hb,hh.convert,he⟩

#guard convert? Term.tw = some [(0,0,0),(1,0,0)]
#guard convert? (Term.psi .nil (Term.psi Term.t1 Term.t1)) =
  some [(0,0,0),(1,1,0),(2,0,0)]
#guard convert? (Term.psi .nil (Term.psi Term.tw (Term.psi Term.t1 .nil))) =
  some [(0,0,0),(1,1,1),(2,1,0)]
#guard convert? (Term.psi .nil (Term.psi (Term.psi .nil Term.tw) (Term.psi Term.tw .nil))) =
  some [(0,0,0),(1,1,1),(2,1,1),(3,0,0),(2,1,0),(1,1,1)]
#guard convert? (Term.psi .nil (Term.psi Term.tw Term.t1)) =
  some [(0,0,0),(1,1,1),(2,0,0)]
#guard convert? (Term.psi .nil (Term.psi (Term.tw.addT Term.tw) (Term.psi Term.tw .nil))) =
  some [(0,0,0),(1,1,1),(2,1,0),(3,2,1),(4,1,0),(1,1,1)]
#guard convert? Term.tW = none

#print axioms convert_iff
#print axioms convert_val
#print axioms extends_first
#print axioms step
#print axioms cofinal_at
end Ytosk.Inverse.Index.NextLayer

