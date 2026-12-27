import Inverse.OmegaBundleClosed

/-! # Decoding a third step at omega without enumerating heights or indices -/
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

structure Input where
  level : Nat
  index : Nat
  step : Nat

def Input.parent (v : Input) := exbOT.step (source (v.level+1)) v.index
def Input.term (v : Input) := exbOT.step v.parent v.step
def Input.out (v : Input) : trio.State :=
  match v.index with
  | 0 => OmegaTower.Bundle.image v.level v.step
  | k+1 => OmegaTower.second v.level k v.step

theorem Input.hit (v : Input) : Hit v.term v.out := by
  rcases v with ⟨n,_|k,j⟩
  · exact OmegaTower.Bundle.search n j
  exact OmegaTower.second_hit n k j

theorem Input.rel (v : Input) : exbOT.Rel v.term v.parent := by
  refine ⟨?_,_,rfl⟩
  intro h
  have he : readTerm v.parent.1 = z := by rw [h];rfl
  unfold parent at he
  rw [OmegaTower.step_eq,OmegaTower.value,(OmegaTower.limit_seq _ _).2] at he
  contradiction

theorem Input.graph (v : Input) : Graph v.parent (OmegaTower.child (v.level+1) v.index) :=
  Joined.omega_graph _ _

theorem Input.lt (v : Input) : v.parent.1 < Joined.bound.1 := by
  apply (read_lt _ _).mp
  apply (source_reach _ _).mp
  have hn : exbOT.Rel v.parent (source (v.level+1)) := ⟨LinkCell.Aligned.ne,v.index,rfl⟩
  exact .tail (.single hn) ⟨(by intro h;cases h),v.level+2,rfl⟩

/-- Remove consecutive unary U nodes and return their number. -/
def peel : T → Nat × T
  | psi s y z =>
    if s = wT then
      let u := peel y
      (u.1+1,u.2)
    else (0,psi s y z)
  | y => (0,y)

def depth : T → Nat
  | z => 0
  | psi s y _ => if s = wT then depth y else depth y + 1

def width : T → Nat
  | z => 0
  | psi _ _ y => width y + 1

def decode : T → Input
  | psi _ y _ =>
    let u := peel y
    match u.2 with
    | z => ⟨u.1-1,0,0⟩
    | psi s b c =>
      if c = z then ⟨u.1-2,width s+1,depth b⟩
      else ⟨u.1-1,0,width c+1⟩
  | z => ⟨0,0,0⟩

theorem peel_eq (h : peel x = (0,x)) (n : Nat) : peel (tower wT x n) = (n,x) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [tower,peel,if_pos rfl,ih]

theorem depth_eq (x : T) (n : Nat) : depth (tower wT x n) = depth x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower,depth,if_pos rfl,ih]

theorem width_nat (n : Nat) : width (natT n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natT,width,ih]

theorem width_mul (n : Nat) : width (mulT Lift.W n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change width (psi wT z (mulT Lift.W n)) = _
    rw [width,ih]

theorem depth_original (n k j : Nat) : depth (OmegaTower.original n k j) = j+1 := by
  have hn := (OmegaTower.finite_lt k).ne
  induction j with
  | zero =>
    change depth (psi (natT k) z z) = _
    rw [depth,if_neg hn];rfl
  | succ j ih =>
    rw [OmegaTower.next_original,depth,if_neg hn,OmegaTower.exactArg,depth_eq,ih]

theorem decode_positive (n k j : Nat) :
    decode (readTerm (exbOT.step (OmegaTower.sub n k) j).1) = ⟨n,k+1,j⟩ := by
  have hn := (OmegaTower.finite_lt k).ne
  obtain ⟨b,he⟩ : ∃ b, OmegaTower.original n k j = psi (natT k) b z := by
    cases j with
    | zero => exact ⟨z,rfl⟩
    | succ j => exact ⟨_,OmegaTower.next_original _ _ _⟩
  have hh := depth_original n k j
  rw [he,depth,if_neg hn,Nat.succ.injEq] at hh
  have hp : peel (psi (natT k) b z) = (0,psi (natT k) b z) := by rw [peel,if_neg hn]
  rw [OmegaTower.actual,OmegaTower.exactArg,he,decode,peel_eq hp]
  simp [width_nat,hh]

theorem decode_zero (n j : Nat) :
    decode (readTerm (exbOT.step (origin n) (j+2)).1) = ⟨n,0,j+2⟩ := by
  have hp : peel (mulT Lift.W (j+2)) = (0,mulT Lift.W (j+2)) := by
    change peel (psi wT z (psi wT z (mulT Lift.W j))) = _
    rfl
  rw [OmegaTower.Bundle.actual,OmegaTower.Bundle.tagValue,OmegaTower.Bundle.core,
    OmegaTower.Bundle.pile,decode,peel_eq hp]
  change (if mulT Lift.W (j+1) = z then _ else _) = _
  have hn : mulT Lift.W (j+1) ≠ z := by intro e;contradiction
  simp [hn,width_mul]

def extra? (α : Term) : Option Mat :=
  let v := decode (readTerm α)
  if v.term.1 = α then some v.out.1 else none

theorem extra_sound (he : extra? α = some M) :
    ∃ v : Input, v.term.1 = α ∧ v.out.1 = M := by
  simp only [extra?] at he
  split at he
  · exact ⟨decode (readTerm α),by assumption,Option.some.inj he⟩
  contradiction

#print axioms decode_positive
#print axioms decode_zero


theorem Input.accepted (v : Input) : Range v.term ∨ extra? v.term.1 = some v.out.1 := by
  rcases v with ⟨n,_|k,j⟩
  · change Range (exbOT.step (origin n) j) ∨ extra? (exbOT.step (origin n) j).1 = _
    match j with
    | 0 =>
      left;rw [OmegaTower.Bundle.source_zero];exact (Graph.old (member_dom _ _)).range
    | 1 =>
      have he : exbOT.step (origin n) 1 = member omegaIndex (n+1) := by
        apply Subtype.ext;apply read_inj
        rw [OmegaTower.Bundle.actual,member,step_value (next omegaIndex) omegaIndex rfl]
        have hh (m : Nat) : tower wT Lift.W m = tower wT z (m+1) := by
          induction m with
          | zero => rfl
          | succ m ih => rw [tower,ih];rfl
        exact congrArg (fun x => psi z x z) (hh (n+1))
      left;rw [he];exact (Graph.old (member_dom _ _)).range
    | j+2 =>
      right;simp only [extra?,decode_zero];exact if_pos rfl
  change Range (exbOT.step (OmegaTower.sub n k) j) ∨ extra? (exbOT.step (OmegaTower.sub n k) j).1 = _
  right;simp only [extra?,decode_positive];exact if_pos rfl

#print axioms Input.accepted
end Deeper
end Ytosk.Inverse.Index.NextLayer

