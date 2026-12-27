import Inverse.VaultSeedTipRoute

/-! # The expansion residual asks only about the two subscripts of a high terminal column -/
namespace Ytosk.Inverse.Vault.Sweep
open Forest Locate ThirdRow Extension.Walk Indirect

def HighTips := ∀ M, residual M → ∀ r L q, Case M r L → par M 0 (r+L) = some q →
  par M 0 q = some r → ¬ Counted M r q → ∀ d k, Front M r q d → Need M r q d k →
    TipRoute M (lower M) r k (exponent M r L q)

theorem complete_of_tips (ht : Matching) (hc : Comparisons) (hb : HighTips) : Complete := by
  apply complete_of_seeds ht hc
  intro M hm r L q h hp hq _ hn
  have hne := (par_lt _ _ _ _ hq).ne'
  obtain ⟨d,hd⟩ := front h hp hne hn
  exact of_tip h hp hne (good_of_returns ht hc) ht hn hd (fun k => hb M hm r L q h hp hq hn d k hd)

#print axioms complete_of_tips
end Ytosk.Inverse.Vault.Sweep

