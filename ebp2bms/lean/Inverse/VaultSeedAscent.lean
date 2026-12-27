import Inverse.VaultSeedLaneRoot

/-! # All constant-height paths are discharged irrespective of their length -/
namespace Ytosk.Inverse.Vault.Sweep
open Forest Locate ThirdRow Extension.Walk

def RisingSeeds := ∀ M, residual M → ∀ r L q, Case M r L → par M 0 (r+L) = some q →
  par M 0 q = some r → ¬ Counted M r q → ∀ d, Indirect.Ascent M r q d → Indirect.Seed M r L q

theorem complete_of_ascent (ht : Matching) (hc : Comparisons) (hb : RisingSeeds) : Complete := by
  apply complete_of_seeds ht hc
  intro M hm r L q h hp hq _ hn
  have hne := (par_lt _ _ _ _ hq).ne'
  obtain ⟨d,hd⟩ := Indirect.front h hp hne hn
  by_cases ha : Indirect.Ascent M r q d
  · exact hb M hm r L q h hp hq hn d ha
  exact Indirect.constant h hp hne (good_of_returns ht hc) ht hn hd ha

#print axioms complete_of_ascent
end Ytosk.Inverse.Vault.Sweep

