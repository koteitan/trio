import Inverse.SuccReach

/-! # Recovering the index, tower height and step number from a term -/
namespace Ytosk.Inverse.Index.SuccTower
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open Extension (next member)
variable {M P N Q : Mat} {ρ : Valn} {a b s x y : T} {n m d p r i j k t : Nat}
variable (X : exbE0.State)

open Relation
open BMRank (rank)
variable {α : Term} {c : exbOT.State} {D : trio.State}

def initialCount (s : T) : T → Nat
  | z => 0
  | psi u y _ => if s = u then initialCount s y + 1 else 0

def occurrences (s : T) : T → Nat
  | z => 0
  | psi u y _ => occurrences s y + if s = u then 1 else 0

theorem count_height (a : T) (n j : Nat) :
    initialCount (succ a) (exactArg a n j) = n+1 := by
  suffices ∀ k, initialCount (succ a) (tower (succ a) (original a n j) k) = k from this _
  intro k
  induction k with
  | zero =>
    cases j with
    | zero => rw [tower];exact if_neg (lt_succ_self a).ne'
    | succ j => rw [tower,next_original,initialCount,if_neg (lt_succ_self a).ne']
  | succ k ih => rw [tower,initialCount,if_pos rfl,ih]

theorem count_skip (a x : T) (n : Nat) :
    occurrences a (tower (succ a) x n) = occurrences a x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower,occurrences,if_neg (lt_succ_self a).ne,ih,Nat.add_zero]

theorem count_steps (a : T) (n j : Nat) :
    occurrences a (exactArg a n j) = j+1 := by
  induction j with
  | zero =>
    rw [exactArg,count_skip]
    change occurrences a (psi a z z) = 1
    rw [occurrences,if_pos rfl];rfl
  | succ j ih => rw [exactArg,count_skip,next_original,occurrences,if_pos rfl,ih]

structure Input where
  index : exbE0.State
  level : Nat
  step : Nat

def Input.term (u : Input) := exbOT.step (source u.index u.level) u.step
def Input.image (u : Input) := child u.index u.level u.step

def extract : T → Option Input
  | psi z (psi s y z) z =>
    let a := init s
    if h : Term.OT (writeTerm a) ∧ writeTerm a < te0 then
      some ⟨⟨_,h⟩,initialCount s y,occurrences a y - 1⟩
    else none
  | _ => none

theorem extract_term (u : Input) : extract (readTerm u.term.1) = some u := by
  rcases u with ⟨X,n,j⟩
  change extract (readTerm (exbOT.step (source X n) j).1) = _
  rw [actual,exactArg,tower,extract]
  simp only [init_succ,write_read,dif_pos X.2]
  have hs := count_height (readTerm X.1) n j
  have ht := count_steps (readTerm X.1) n j
  rw [exactArg,tower,initialCount,if_pos rfl] at hs
  rw [exactArg,tower,occurrences,if_neg (lt_succ_self _).ne,Nat.add_zero] at ht
  rw [Nat.succ.inj hs,ht];rfl

def decode? (t : Term) : Option Mat :=
  match extract (readTerm t) with
  | some u => if u.term.1 = t then some u.image.1 else none
  | none => none

theorem decode_iff : decode? α = some M ↔ ∃ u : Input, u.term.1 = α ∧ u.image.1 = M := by
  constructor
  · unfold decode?
    cases he : extract (readTerm α) with
    | none => simp
    | some u =>
      dsimp only
      split
      · rename_i h;exact fun he => ⟨u,h,Option.some.inj he⟩
      simp
  rintro ⟨u,rfl,rfl⟩
  rw [decode?,extract_term];simp

theorem decode_step (n j : Nat) :
    decode? (exbOT.step (source X n) j).1 = some (child X n j).1 :=
  decode_iff.mpr ⟨⟨X,n,j⟩,rfl,rfl⟩

theorem decode_val (h : decode? α = some M) : Principal.standard M ∧ Val M (readTerm α) := by
  obtain ⟨u,rfl,rfl⟩ := decode_iff.mp h
  exact ⟨u.image.2,child_val _ _ _⟩

#guard decode? (Term.psi .nil (Term.psi Term.t1 Term.t1)) =
  some [(0,0,0),(1,1,0),(2,0,0)]
#guard decode? (Term.psi .nil (Term.psi (Term.tw.addT Term.t1) (Term.psi Term.tw .nil))) =
  some [(0,0,0),(1,1,1),(2,1,0),(3,2,0),(4,1,0),(1,1,1)]
#guard decode? Term.tw = none
#guard decode? Term.tW = none

#print axioms decode_iff
#print axioms decode_val
end Ytosk.Inverse.Index.SuccTower
