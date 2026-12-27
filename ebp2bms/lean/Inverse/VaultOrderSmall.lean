import Inverse.VaultOrderEarlier

/-! # No subscript before the last column grows in either lower-row expansion -/
namespace Ytosk.Inverse.OrderProof
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

variable (good : Regular)

def Below (M : Mat) (n : Nat) :=
  ∀ i, i < M.length-1 → (valuation (expand M n)).v i ≤ (valuation M).v i

include good

theorem firstRow (h : Horizontal.Case M r L) (k : Nat) : Below M (k+3) := by
  open Horizontal Horizontal.Local in
    intro i hi
    have hx := h.len
    have hn' : 2 ≤ k+3 := by omega
    rw [h.step]
    have hn := good _ (h.standard_step (k+3))
    have hu := upper h k hn (Truncation.drop h.std h.len h.good (good _ (Sibling.take h.std)).ot_o r)
    have ht : i < (copies M r L (k+3)).length := by
      rw [h.length]
      have := Nat.mul_le_mul_right L hn'
      omega
    have hv := (h.values hn' i ht).2
    by_cases hir : i < r
    · by_cases hd : DepX M (r+L) false i
      · exact (((calls h (k+1) hn hu i hir).2 hd).bounds).2.2.2.1
      exact ((hv (fun he => hd he.2)).trans (tau_v_lt hir)).le
    exact ((hv (fun he => by omega)).trans (tau_v_x hn' (by omega))).le

theorem secondRow (h : Pivot.Case M r L d) (k : Nat) : Below M (k+3) := by
  open Pivot.Local in
    intro i hi
    have hl := h.len
    have hi' : i < r+L := by omega
    have hs := partial_step h (by omega : 2 ≤ k+3)
    by_cases hd : DepX M (r+L) false i
    · have hg := good _ h.std
      have hv : Check M r L k := by
        have ht := initial_zero h hg (good _ (Sibling.take h.std)).ot_o
        rw [← Nat.zero_add k]
        apply check h hg ht
        intro t _
        apply valid_of_outputs h
        apply (good _ _).ot_o
        rw [h.step];exact h.standard_step _
      exact ((engine h hg hs hv.1 (seed_form h hg k) hv.2 i hi').2 hd).bounds.2.2.2.1
    exact ((unaffected h hs hi').2 hd).symm.le

#print axioms firstRow
#print axioms secondRow

end Ytosk.Inverse.OrderProof

