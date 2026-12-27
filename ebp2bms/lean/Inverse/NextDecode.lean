import Inverse.NextCofinal

/-! # Reading the index of a basic sequence term below epsilon zero -/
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

def rest : Term → Term
  | .nil => .nil
  | .cons _ _ t => t

def arg : Term → Term
  | .nil => .nil
  | .cons _ b _ => b

def number : Term → Term → Nat
  | .nil, _ => 0
  | .cons _ b .nil, t =>
    if b.dom = Term.t1 then Extension.count t else number b (arg t)
  | .cons _ _ (.cons a b c), t => number (.cons a b c) (rest t)

theorem counted (a b : Term) (i : Nat) : Extension.count (Term.repeatPrin a b i) = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Term.repeatPrin,Extension.count,ih]

theorem recover (ha : AllNil α) (ho : α.OT) (hd : α.dom = Term.tw) (i : Nat) :
    number α (α.fs (Term.numeral i)) = i := by
  induction α with
  | nil => contradiction
  | cons a b t _ ihb iht =>
    obtain ⟨rfl,hb,ht⟩ := ha
    cases t with
    | nil =>
      have hn : b ≠ .nil := by rintro rfl;contradiction
      rcases Term.dom_eq_one_or_tw _ (Term.OT_snd ho) (Term.lt_trans (small hb) te0_lt_tW) hn with h|h
      · rw [number,if_pos h,Term.fs_psi_of_one_numeral h,counted]
      rw [number,if_neg (by rw [h];decide),Term.fs_psi_of_tw h]
      exact ihb hb (Term.OT_snd ho) h
    | cons =>
      rw [Term.fs,number]
      exact iht ht (Term.OT_tail ho) hd

def spine : T → Nat × T
  | z => (0,z)
  | psi s z _ => (0,s)
  | psi _ (psi a b c) _ =>
      let v := spine (psi a b c)
      (v.1+1,v.2)

theorem spine_om (s x : T) (n : Nat) : spine (tower s (Om x) n) = (n,x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tower]
    generalize he : tower s (Om x) n = v at *
    cases v with
    | z => cases n <;> contradiction
    | psi a b c => rw [spine,ih]

structure LimitInput where
  index : exbE0.State
  limit : index.1.dom = Term.tw
  level : Nat
  step : Nat

namespace LimitInput
def term (u : LimitInput) := exbOT.step (member u.index (u.level+1)) u.step

def extract : T → Option LimitInput
  | psi z (psi s y z) z =>
    let v := spine y
    let α := writeTerm s
    if h : (Term.OT α ∧ α < te0) ∧ α.dom = Term.tw then
      some ⟨⟨α,h.1⟩,h.2,v.1,number α (writeTerm v.2)⟩
    else none
  | _ => none

theorem extract_term (u : LimitInput) : extract (readTerm u.term.1) = some u := by
  rcases u with ⟨X,h,n,i⟩
  change extract (readTerm (exbOT.step (member X (n+1)) i).1) = _
  rw [Band.actual h,midway,extract]
  simp only [spine_om,write_read,dif_pos (show _ ∧ _ from ⟨X.2,h⟩),
    recover (allNil_of_state X) X.2.1 h]
  rfl

def matrix? (u : LimitInput) : Option Mat :=
  if (lastExp u.index.1).dom = Term.t1 then
    match u.step with
    | 0 => some (LinkFirst.matrixAt u.index u.level)
    | i+1 => some (expand (Band.state u.index u.level).1 (i+1))
  else
    match u.step with
    | 0 => some (Band.first u.index u.level)
    | i+1 => some (Band.positive u.index u.level i).1

theorem sound (u : LimitInput) (he : u.matrix? = some M) :
    ∃ D, Point u.index u.level u.term D ∧ D.1 = M := by
  rcases u with ⟨X,hd,n,i⟩
  rcases Band.split_limit hd with h|h
  · cases i with
    | zero =>
      simp only [matrix?,show _ = Term.t1 from h,if_true,Option.some.injEq] at he
      exact ⟨_,.link h n 0,he⟩
    | succ i =>
      simp only [matrix?,show _ = Term.t1 from h,if_true,Option.some.injEq] at he
      exact ⟨_,.link h n (i+1),he⟩
  have hh := Band.inside_iff.mp h
  cases i with
  | zero =>
    obtain ⟨D,hD,hg⟩ := h.first_hit n
    simp only [matrix?,hh,if_neg (by decide : Term.tw ≠ Term.t1),Option.some.injEq] at he
    exact ⟨D,.inner h 0 hg,hD.trans he⟩
  | succ i =>
    simp only [matrix?,hh,if_neg (by decide : Term.tw ≠ Term.t1),Option.some.injEq] at he
    exact ⟨_,.inner h _ (h.positive_hit n i),he⟩

end LimitInput


def limit? (t : Term) : Option Mat :=
  match LimitInput.extract (readTerm t) with
  | some u => if u.term.1 = t then u.matrix? else none
  | none => none

theorem limit_sound (he : limit? α = some M) :
    ∃ a D, Graph a D ∧ a.1 = α ∧ D.1 = M := by
  unfold limit? at he
  cases ht : LimitInput.extract (readTerm α) with
  | none => rw [ht] at he;contradiction
  | some u =>
    rw [ht] at he
    dsimp only at he
    split at he
    · obtain ⟨D,hg,hD⟩ := u.sound he
      exact ⟨_,_,.point hg,by assumption,hD⟩
    contradiction

theorem decode_limit (u : LimitInput) : limit? u.term.1 = u.matrix? := by
  rw [limit?,u.extract_term];simp

theorem decode_inner (h : Band.Inside X) (hh : Hit (exbOT.step (member X (n+1)) i) D) :
    limit? (exbOT.step (member X (n+1)) i).1 = some D.1 := by
  have hd := Band.inside_iff.mp h
  refine (decode_limit ⟨X,h.dom,n,i⟩).trans ?_
  cases i with
  | zero =>
    obtain ⟨E,he,hg⟩ := h.first_hit n
    rw [hh.unique hg,he]
    simp [LimitInput.matrix?,hd,show Term.tw ≠ Term.t1 by decide]
  | succ i =>
    rw [hh.unique (h.positive_hit n i)]
    simp [LimitInput.matrix?,hd,show Term.tw ≠ Term.t1 by decide]

theorem decode_link (h : LinkCell.Linked X.1) (n i : Nat) :
    limit? (exbOT.step (member X (n+1)) i).1 = some (LinkFirst.image h n i).1 := by
  refine (decode_limit ⟨X,h.info.2.1,n,i⟩).trans ?_
  cases i <;> simp [LimitInput.matrix?,show _ = Term.t1 from h,LinkFirst.image,LinkFirst.first]
  rfl

#print axioms limit_sound
#print axioms decode_inner
#print axioms decode_link
end Ytosk.Inverse.Index.NextLayer

