import Inverse.VaultThirdGlue

/-! # Third-row expansion by two fixed evaluators, with no term hypotheses -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Block

/-- Last copy. The subscript at its first column is a parameter. -/
def finishAt (M : Mat) (r : Nat) (v : T) :=
  let P := expand M 1
  (run M P r P.length v z (2*P.length)).o r

/-- Subscript passed to the next copy. -/
def next (M : Mat) (r L : Nat) (v : T) :=
  let P := expand M 2
  (run M P r (r+L) v z (2*P.length)).v (r+L)

/-- Output passed to the preceding copy. -/
def combine (M : Mat) (r L : Nat) (v x : T) :=
  let P := expand M 2
  (run M P r (r+L) v x (2*P.length)).o r

def fold (M : Mat) (r L : Nat) : Nat → T → T
  | 0, v => finishAt M r v
  | n+1, v => combine M r L v (fold M r L n (next M r L v))

section
variable (h : Case M r L)
include h

theorem fold_eq (n : Nat) (hs : Solves (expand M (n+1)) r σ) (ho : Outside M r σ) :
    fold M r L n (σ.v r) = σ.o r := by
  have hp := h.pos
  induction n generalizing σ with
  | zero =>
    have hl : r < (expand M 1).length := by rw [h.length,one_mul];omega
    exact (finish h hs ho).read (h.standard_step 1) hl hl (by intro;omega)
  | succ n ih =>
    have hn : 2 ≤ n+2 := by omega
    have hl := (h.cut (le_refl 2)).size
    have hb := initial h hn hs ho
    have hv : next M r L (σ.v r) = (pull r L σ).v r := by
      simp only [next,hb.advance (h.standard_step 2) hl (by omega),pull,sft,le_refl,if_true]
    rw [fold,hv,ih ((shift h (by omega : 1 ≤ n+1)).solves hs) (outside_pull ho)]
    exact hb.read (h.standard_step 2) (by omega) (by omega) (fun _ => rfl)

theorem solution (n : Nat) : Solves (expand M n) r (valuation (expand M n)) := by
  have hs := h.standard_step n
  have hc := consistent hs.1 hs.2
  exact ⟨fun i _ hi => (hc _ hi).1,fun i _ hi => (hc _ hi).2⟩

theorem boundary (n : Nat) :
    (valuation (expand M (n+2))).o (r+L) =
      fold M r L n ((valuation (expand M 2)).v (r+L)) := by
  have hn : 2 ≤ n+2 := by omega
  have he := fold_eq h n ((shift h (by omega : 1 ≤ n+1)).solves (solution h (n+2)))
    (outside_pull (outside h (by omega : 1 ≤ n+2)))
  simp only [pull,sft,le_refl,if_true,(h.common hn).1] at he
  exact he.symm

theorem formula (ha : Atomic M) (n : Nat) :
    evaluate (expand M (n+2)) =
      Pivot.read (lower M) 0 (fold M r L n ((valuation (expand M 2)).v (r+L))) := by
  rw [h.value ha (by omega),boundary h]

#print axioms fold_eq
#print axioms boundary
#print axioms formula
end
end Block
end Ytosk.Inverse.ThirdRow
