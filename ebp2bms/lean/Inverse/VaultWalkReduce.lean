import Inverse.VaultWalkPairs

/-! # Two local regularity checks and the uncounted last upgrade -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open V3Main.SeedPF ACpF
namespace Walk
variable {f f' : ColCall} {u' : T}

def Matching := ∀ M, standard M → Twins M (valuation M)

def Inspect := ∀ M p, standard M → p+1 = M.length → Valid (M.take p) →
  ∀ rk i, Ready M (valuation M) rk i → Earlier M (valuation M) rk i → Ties M p i ∧ Clear M p i

theorem review (ht : Matching) (hi : Inspect) : Review := by
  intro M p hs hl ho rk i h hh
  obtain ⟨hp,hc⟩ := hi M p hs hl ho rk i h hh
  exact ⟨pairs ⟨hs,hl,ho.1.1⟩ h hh (ht M hs) hp,hc⟩
end Walk
end Ytosk.Inverse.Extension

namespace Ytosk.Inverse.Vault.Sweep
open T Forest Locate ThirdRow Extension.Walk
open Principal (standard)

def HiddenTest := ∀ M, residual M → ∀ r L q, RootGap M r L q →
  upg M (q-1) = some q → ¬ Counted M r q → Indirect.test M r L q = true

theorem complete_of_twins (ht : Matching) (hi : Inspect) (hb : HiddenTest) : Complete := by
  have hv := review ht hi
  apply complete_of_review hv
  intro M hr r L q h
  have hs := (eligible_of_mem (List.mem_filter.mp hr.1).1).1
  rcases h.2.2.2.2.2.2 with ⟨hu,hn⟩|⟨_,_,_,hne,_⟩
  · exact hb M hr r L q h hu hn
  exact (hne (upgrade_order hs (good_iff.mpr hv M hs) (consistent hs.1 hs.2) (ht M hs))).elim

#print axioms complete_of_twins
end Ytosk.Inverse.Vault.Sweep

