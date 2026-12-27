import Inverse.VaultSeedBefore

/-! # The old input is bounded by the prefix before the new child -/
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



theorem prefix_le (hnc : ¬ Counted M r q)
    (gt : Good3 (expand M 1) (valuation (expand M 1)))
    (gp : Good3 (lower M) (valuation (lower M))) :
    input (expand M 1) r ≤ start M r q ∧
    (input (expand M 1) r = z ∨ (valuation (expand M 1)).v r = (valuation M).v r) := by
  obtain ⟨hcl,hT,hP,R,he⟩ := short h hp hne hnc
  by_cases hc : CL (expand M 1) r = []
  · have hz : input (expand M 1) r = z := by rw [input,hc];rfl
    rw [hz]
    exact ⟨z_le _,.inl rfl⟩
  have D : Extension.Data (lower M) (r+L) := by
    refine ⟨Sibling.take (h.standard_step 2),?_,by rwa [hT]⟩
    rw [lower,List.length_take,← h.len]
    have := (h.cut (le_refl 2)).size
    omega
  obtain ⟨hu,hl⟩ := grow_before D gp (par_lt _ _ _ _ h.par) hP
    (by rw [hT];exact ⟨R,he⟩) (by rwa [hT])
  rw [hT] at hu hl
  have hv : (valuation (expand M 1)).v r = (valuation M).v r := by
    have D' : Extension.Data M (r+L) := ⟨h.std,h.len,by rwa [← h.one_step]⟩
    obtain ⟨j,K,hj⟩ := List.exists_cons_of_ne_nil hc
    rw [h.one_step] at hj ⊢
    have hf : CL M r = [] ++ j::(K ++ R) := by rw [hcl,he,h.one_step,hj];rfl
    exact (Extension.Walk.same D' hf (by simp [hj])).1
  rw [hu,hv] at hl
  exact ⟨hl,.inr hv⟩

#print axioms prefix_le

end Indirect
end Ytosk.Inverse.ThirdRow

