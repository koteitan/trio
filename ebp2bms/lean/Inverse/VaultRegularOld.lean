import Inverse.VaultRegularSide

/-! # A single root controls all the old columns -/
namespace Ytosk.Inverse.Regularity
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

open Truncation (Outputs)
open Pivot Pivot.Local
variable (h : Pivot.Case M r L d)

open OrderProof ThirdRow AT0
variable (good : Terms) (H : Scene M N r L q n) (hg : Good3 M (valuation M))
include good H hg

theorem old (hu : Dec N r ∧ (valuation N).o r ≤ (valuation M).o r) :
    ∀ i, i < r+L → Dec N i ∧ (valuation N).v i ≤ (valuation M).v i := by
  have h := H.source
  obtain ⟨rk,R⟩ := rk_std h.std.1 h.std.2
  have hl := h.len
  have aux (b : Nat) (i) (hi : i < r+L) :
      (rk false i ≤ b → (valuation N).v i ≤ (valuation M).v i) ∧
      (rk true i ≤ b → (q ≠ r → i ≠ q) → Dec N i ∧ (valuation N).o i ≤ (valuation M).o i) := by
    induction b using Nat.strong_induction_on generalizing i with
    | _ b ih =>
      constructor
      · intro hb
        exact sub good H hg R hi
          (fun j hj hx => (ih _ (hx.trans_le hb) j hj).1 le_rfl)
          (fun j hj hx hd => ((ih _ (hx.trans_le hb) j hj).2 le_rfl hd).2)
      intro hb hd
      by_cases hr : i = r
      · rw [hr];exact hu
      have hh := (R i (by omega)).1
      exact out good H hg R hi hr (by grind) ((ih _ (hh.trans_le hb) i hi).1 le_rfl)
        (fun j hj hx => (ih _ (hx.trans_le hb) j hj).2 le_rfl)
  intro i hi
  refine ⟨?_,(aux _ i hi).1 le_rfl⟩
  by_cases hd : q ≠ r → i ≠ q
  · exact ((aux _ i hi).2 le_rfl hd).1
  push Not at hd
  obtain ⟨hne,rfl⟩ := hd
  rw [H.dest,Dec,cvals_eq_mapC (consistent (h.standard_step n).1 (h.standard_step n).2),
    (Indirect.layout h H.parent hne H.reps).2.1,List.map_singleton]
  exact List.pairwise_singleton _ _

#print axioms old

end Ytosk.Inverse.Regularity

