import Inverse.VaultSeedLast

/-! # All counted edges are discharged up to the index of a terminal column -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
variable (h : Case M r L) (hp : par M 0 (r+L) = some q) (hne : q ≠ r)
  (hg : Good3 M (valuation M)) (hn : 2 ≤ n)
include h hp hne



open Extension.Walk

theorem of_tip (good : ∀ P, standard P → Good3 P (valuation P))
    (ht : Matching) (hnc : ¬ Counted M r q) (hf : Front M r q d)
    (htip : ∀ k, Need M r q d k → TipRoute M (lower M) r k (exponent M r L q)) :
    Seed M r L q := by
  by_cases hn : CL M d = []
  · have hq := (rows h hp hne).1
    exact linked h hp hne good ht hnc (hf.linked h.std (good _ h.std) hq (Gate.uncounted h hq hnc).2 hn)
  obtain ⟨rk,H⟩ := setup h hp hne good (ht _ h.std) hnc hf
  obtain ⟨A,hA⟩ := hf.last
  obtain ⟨hcl,_,hP,_⟩ := short h hp hne hnc
  rw [← hcl,hA] at hP
  have hv := (lowered h hp hne good hnc).2.1
  have hh := H.top hA hP hn htip
  unfold acc at hh
  rw [hv] at hh
  unfold Seed Indirect.start
  rw [← hcl,hA]
  exact hh

#print axioms of_tip

end Indirect
end Ytosk.Inverse.ThirdRow

