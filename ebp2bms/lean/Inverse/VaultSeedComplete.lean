import Inverse.VaultSeedSound

/-! # The sole remaining expansion test compares two matrices of the same length -/
namespace Ytosk.Inverse.Vault.Sweep
open Forest Locate ThirdRow Extension.Walk

def Seeds := ∀ M, residual M → ∀ r L q, Case M r L → par M 0 (r+L) = some q →
  par M 0 q = some r → upg M (q-1) = some q → ¬ Counted M r q → Indirect.Seed M r L q

theorem complete_of_seeds (ht : Matching) (hc : Comparisons) (hb : Seeds) : Complete := by
  have hg := good_of_returns ht hc
  apply complete_of_hidden hg
  · intro M hr
    have hs := (eligible_of_mem (List.mem_filter.mp hr.1).1).1
    exact upgrade_order hs (hg _ hs) (consistent hs.1 hs.2) (ht _ hs)
  intro M hr r L q h hp hq _ _ hu hn k
  have hne := (par_lt _ _ _ _ hq).ne'
  obtain ⟨hl,hh⟩ := Indirect.seed_bounds h hp hne hg hn (hb M hr r L q h hp hq hu hn) (k+1)
  refine ⟨k,le_rfl,0,?_⟩
  unfold Local.Comparison
  rw [Nat.zero_add]
  exact ⟨hl.le,hh.le⟩

#print axioms complete_of_seeds
end Ytosk.Inverse.Vault.Sweep

