import Inverse.VaultSeedAll

/-! # No further estimates on fundamental sequences are needed -/
namespace Ytosk.Inverse.Vault.Sweep
open Forest Locate ThirdRow Extension.Walk

open Principal (standard)

theorem complete_of_order (ht : Matching) (hg : ∀ M, standard M → Good3 M (valuation M)) :
    Complete := by
  apply complete_of_hidden hg
  · intro M hr
    have hs := (eligible_of_mem (List.mem_filter.mp hr.1).1).1
    exact upgrade_order hs (hg _ hs) (consistent hs.1 hs.2) (ht _ hs)
  intro M hr r L q h hp hq _ _ hu hn k
  have hne := (par_lt _ _ _ _ hq).ne'
  obtain ⟨d,hd⟩ := Indirect.front h hp hne hn
  obtain ⟨hl,hh⟩ := Indirect.seed_bounds h hp hne hg hn (Indirect.from_matching h hp hne hg (ht _ h.std) hn hd) (k+1)
  refine ⟨k,le_rfl,0,?_⟩
  unfold Local.Comparison
  rw [Nat.zero_add]
  exact ⟨hl.le,hh.le⟩

theorem complete_of_comparisons (ht : Matching) (hc : Comparisons) : Complete :=
  complete_of_order ht (good_of_returns ht hc)

#print axioms complete_of_order
#print axioms complete_of_comparisons
end Ytosk.Inverse.Vault.Sweep

