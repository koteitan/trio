import Inverse.VaultRegularCopy

/-! # Shortening a regular matrix and comparing its outputs -/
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

open OrderProof
variable (good : Terms)
include good

theorem shorter (hs : standard M) (hg : Good3 M (valuation M)) (p : Nat) :
    Good3 (M.take p) (valuation (M.take p)) ∧
    ∀ i, i < p → (valuation (M.take p)).o i ≤ (valuation M).o i := by
  induction M using List.reverseRecOn with
  | nil => simp;exact hg
  | append_singleton M x ih =>
    by_cases hl : (M ++ [x]).length ≤ p
    · rw [List.take_of_length_le hl];exact ⟨hg,fun _ _ => le_rfl⟩
    have he : (M ++ [x]).take M.length = M := by simp
    have hm := Sibling.take (i:=M.length) hs
    have hh := Truncation.erase hs (p:=M.length) (by simp) hg (good _ hm).ot_o
    rw [he] at hm hh
    simp at hl
    rw [List.take_append_of_le_length (by omega)]
    obtain ⟨hd,hu⟩ := ih hm hh.1
    exact ⟨hd,fun i hi => (hu i hi).trans (hh.2 i (by omega)).1⟩

theorem earlierStep (hs : standard M) (hn : n ≤ m)
    (hg : Good3 (expand M m) (valuation (expand M m))) :
    Good3 (expand M n) (valuation (expand M n)) ∧
      ∀ i, i < (expand M n).length → (valuation (expand M n)).o i ≤ (valuation (expand M m)).o i := by
  obtain ⟨A,hA⟩ := expansion_prefix M hn
  have hi : standard (expand M m) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
  have he : (expand M m).take (expand M n).length = expand M n := by rw [hA,List.take_left]
  have hh := shorter good hi hg (expand M n).length
  rwa [he] at hh

#print axioms earlierStep

end Ytosk.Inverse.Regularity

