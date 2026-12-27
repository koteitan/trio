import Inverse.VaultSeedTwo

/-! # Only paths going past the grandchild still need a comparison -/
namespace Ytosk.Inverse.Vault.Sweep
open Forest Locate ThirdRow Extension.Walk

def DeepSeeds := ∀ M, residual M → ∀ r L q, Case M r L → par M 0 (r+L) = some q →
  par M 0 q = some r → ¬ Counted M r q →
    ∀ d e, Indirect.Flat M r q d e → CL M e ≠ [] → Indirect.Seed M r L q

theorem complete_of_deep (ht : Matching) (hc : Comparisons) (hb : DeepSeeds) : Complete := by
  apply complete_of_seeds ht hc
  intro M hm r L q h hp hq _ hn
  by_contra hf
  obtain ⟨d,e,he,hcl⟩ := Indirect.deep h hp (par_lt _ _ _ _ hq).ne' (good_of_returns ht hc) ht hn hf
  exact hf (hb M hm r L q h hp hq hn d e he hcl)

#print axioms complete_of_deep
end Ytosk.Inverse.Vault.Sweep

