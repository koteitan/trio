import Inverse.WeakLow
import Inverse.WeakEpsilon

/-! # Moving to the next limit epsilon index -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open Googology Googology.Notation.ExBuchholz
open Epsilon (Points number number_rank)
open BMRank (rank Correct)
open Ordinal
open scoped Ordinal
variable {A B : trio.State} {X Y : Points}

theorem summit_regular (hp : Fixed.Regular P) : Fixed.Regular (summit P) := by
  have he : summit P = Powers.put P 1 := by
    rw [summit,diag,List.append_assoc];rfl
  rw [he]
  have hl := Powers.length P 1
  have h1 := hp.length
  refine ⟨⟨Powers.atomic hp.atomic,?_,by omega⟩,?_⟩
  · intro i hi
    rcases lt_trichotomy i P.length with h|rfl|h
    · rw [← col_take _ h,Powers.put,List.take_left]
      exact hp.free _ h
    · rw [Powers.start];decide
    rw [Powers.leaf h hi];decide
  rw [Powers.leaf (by omega : P.length < (Powers.put P 1).length-1) (by omega)]
  decide

theorem summit_certified (hp : Fixed.Regular P) (ht : Certified P) : Certified (summit P) := by
  obtain ⟨b,hb⟩ := base hp.atomic hp.free ht
  have h := hb.summit_tree hp
  unfold Certified;rw [h.eval];exact h

def jump (A : trio.State) (h : Fixed.Regular A.1) : trio.State :=
  ⟨summit A.1,summit_std A.2 h⟩

theorem step_summit (P : Mat) (n : Nat) :
    expand (summit P) n = Low.series P [] n := by
  rw [summit,show diag P = Low.put P [] by simp [Low.form,Low.block,diag,TRIO.shiftr01],
    Low.repeat_step]

theorem step_succ (P : Mat) (n : Nat) :
    expand (summit P) (n+1) = diag (expand (summit P) n) := by
  rw [step_summit,step_summit,Low.series_succ]
  simp [Low.form,Low.block,diag,TRIO.shiftr01]

theorem step_zero (P : Mat) : expand (summit P) 0 = P := by simp [step_summit,Low.series]

theorem step_large (h : Fixed.Regular A.1) (n : Nat) :
    Fixed.Large (trio.step (jump A h) n).1 := by
  induction n with
  | zero =>
    change Fixed.Large (expand (summit A.1) 0)
    rw [step_zero];exact h.toLarge
  | succ n ih =>
    apply (Epsilon.iff_large _).mp
    apply Epsilon.diag_fixed (P := ⟨trio.step (jump A h) n,ih.atomic⟩)
    exact step_succ A.1 n

def line (h : Fixed.Regular A.1) (n : Nat) : Points :=
  ⟨trio.step (jump A h) n,step_large h n⟩

theorem line_number (h : Fixed.Regular A.1) (n : Nat) :
    number (line h n) = number (point h) + n := by
  induction n with
  | zero =>
    have he : line h 0 = point h := Subtype.ext (Subtype.ext (step_zero A.1))
    rw [he,Nat.cast_zero,add_zero]
  | succ n ih =>
    rw [Epsilon.number_step (line h n) _ (step_succ A.1 n),ih,Nat.cast_succ,← add_assoc,
      Order.succ_eq_add_one]

theorem jump_number (h : Fixed.Regular A.1) :
    number (point (A := jump A h) (summit_regular h)) = number (point h) + ω := by
  have hh : Fixed.Regular (jump A h).1 := summit_regular h
  apply le_antisymm
  · rw [number_sup hh]
    apply Ordinal.iSup_le
    intro n
    change number (line h (n+2)) ≤ _
    rw [line_number]
    exact (add_lt_add_right (natCast_lt_omega0 _) _).le
  rw [← iSup_natCast,Ordinal.add_iSup]
  apply Ordinal.iSup_le
  intro n
  rw [← line_number]
  apply le_of_lt
  apply number_lt.mpr
  exact BMRank.decrease ⟨hh.atomic.1,n,rfl⟩

theorem jump_rank (h : Fixed.Regular A.1) :
    rank (jump A h) = Ord.eps (number (point h) + ω) := by
  rw [← jump_number h]
  exact number_rank (point (A := jump A h) (summit_regular h))

theorem fan_regular : Fixed.Regular Fan.summit.1 := by
  refine ⟨⟨⟨by decide,?_⟩,?_,by decide⟩,by decide⟩
  · intro i hi hl
    change i < 4 at hl
    interval_cases i <;> decide
  intro i hi
  change i < 4 at hi
  interval_cases i <;> decide

#print axioms jump_number
#print axioms jump_rank
#print axioms summit_certified
end Ytosk.Inverse.Weak
