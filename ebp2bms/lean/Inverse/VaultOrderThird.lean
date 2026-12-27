import Inverse.VaultOrderOut

/-! # Simultaneous induction on old output and subscript calls -/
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

include good in
theorem thirdRow (h : ThirdRow.Case M r L) (ht : Twins M (valuation M)) (k : Nat) :
    Below M (k+3) := by
  obtain ⟨q,hq⟩ := h.prev
  let N := expand M (k+3)
  have H : Scene M N r L q (k+3) := ⟨h,hq,by omega,rfl⟩
  obtain ⟨rk,R⟩ := rk_std h.std.1 h.std.2
  have hl := h.len
  have aux (b : Nat) (i) (hi : i < r+L) :
      (rk false i ≤ b → (valuation N).v i ≤ (valuation M).v i) ∧
      (rk true i ≤ b → (q ≠ r → i ≠ q) → (valuation N).o i ≤ (valuation M).o i) := by
    induction b using Nat.strong_induction_on generalizing i with
    | _ b ih =>
      constructor
      · intro hb
        exact H.sub good R hi
          (fun j hj hx => (ih _ (hx.trans_le hb) j hj).1 le_rfl)
          (fun j hj hx => (ih _ (hx.trans_le hb) j hj).2 le_rfl)
      intro hb hd
      by_cases hr : i = r
      · rw [hr];exact H.atRoot good ht (k:=k) rfl
      have hh := (R i (by omega)).1
      exact H.out good R hi hr (by grind) ((ih _ (hh.trans_le hb) i hi).1 le_rfl)
        (fun j hj hx => (ih _ (hx.trans_le hb) j hj).2 le_rfl)
  intro i hi
  exact (aux _ i (by omega)).1 le_rfl

#print axioms thirdRow

end Ytosk.Inverse.OrderProof

