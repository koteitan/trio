import Inverse.VaultCarrierTest
import Inverse.VaultObstruction

/-! # The residual sweep includes the indirect exponent case -/
namespace Ytosk.Inverse.Vault.Sweep
open T Forest Locate
open Principal (standard)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Replay
open BMRank (Correct rank)
variable {c : Cursor} {M : Mat} {i k n f : Nat} {P : Mat → Bool} {D : trio.State}


def refined (n : Nat) := (remain n).filter fun M => !Horizontal.Carrier.found M

theorem refined_iff :
    Complete ↔ ∀ n, ∀ M ∈ refined n, Remaining.At M := by
  rw [complete_iff]
  constructor
  · exact fun h n M hm => h n M (List.mem_filter.mp hm).1
  intro h n M hm
  obtain ⟨hs,ha,_⟩ := mem_iff.mp hm
  cases ht : Horizontal.Carrier.found M with
  | true => exact Horizontal.Carrier.found_sound hs ha ht
  | false => exact h n M (List.mem_filter.mpr ⟨hm,by simp [ht]⟩)

theorem refined_of (ob : Obstruction D) (hl : D.1.length ≤ n) :
    D.1 ∈ refined n := by
  refine List.mem_filter.mpr ⟨ob.listed _ hl,?_⟩
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  intro h
  have hv := Horizontal.Carrier.found_sound D.2 ob.large.atomic h
  have hc := (defect_iff ob.increasing).mp ob.defect
  apply hc
  apply (Recurrence.limit_iff ob.large ob.earlier).mp
  apply BMRank.of_tree
  apply Forest.certify ob.earlier ob.large.atomic _ hv
  rw [← Weak.atomic_root ob.large.atomic D.2.1 D.2.2]
  exact hv.1

theorem refined_limit_iff : Complete ↔
    ∀ n, ∀ M ∈ refined n, Fixed.Large M → Recurrence.Limit (Recurrence.sequence M) (evaluate M) := by
  constructor
  · intro hc n M hm hl
    let D : trio.State := ⟨M,(eligible_of_mem (List.mem_filter.mp hm).1).1⟩
    exact (Recurrence.limit_iff hl (earlier hc D)).mp (BMRank.complete_iff.mp hc D)
  intro h
  by_contra hn
  obtain ⟨D,hD⟩ := obstruction_iff.mp hn
  exact (defect_iff hD.increasing).mp hD.defect (h _ _ (refined_of hD le_rfl) hD.large)

#print axioms refined_iff
#print axioms refined_limit_iff
end Ytosk.Inverse.Vault.Sweep
