import Inverse.VaultWalkPieces

/-! # Pull a hidden large argument through omega exponentiation -/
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

structure Ceiling (s b : T) : Prop where
  pos : z < s
  whole : psi s z z ≤ b
  each : ∀ t ∈ summands b, psi s z z ≤ t

theorem hidden_power (hc : Ceiling s b) (ho : isOT t = true)
    (hh : Hidden a s b (omega t)) : Hidden a s b t := by
  by_cases hl : t < E0
  · rw [omega_small hl,Hidden] at hh
    rcases hh with ⟨_,_,h⟩|⟨_,h|h⟩|h
    · exact ((hl.trans_le ((psi_lt_psi_z_iff.mpr (.inl hc.pos) :
        E0 < psi s z z).le.trans hc.whole)).not_ge h).elim
    · exact False.elim h
    · exact h
    exact False.elim h
  cases t with
  | z => exact (hl (z_lt_psi _ _ _)).elim
  | psi w y c =>
    rw [omega_big ho hl,Hidden] at hh
    rcases hh with ⟨ha,hw,hb⟩|⟨ha,h|h⟩|h
    · rw [Hidden]
      left
      refine ⟨ha,hw,le_of_not_gt fun hy => hb.not_gt ?_⟩
      have hle : (split y (psi (succ w) z z)).1 ≤ y :=
        (le_app_self _ _).trans_eq (split_app _ _)
      apply app_lt_of_lt (hle.trans_lt hy)
      intro r hr
      have hm : psi w y c < psi s z z := psi_lt_psi_z_iff.mpr (.inl hw)
      apply (head_le_self _).trans_lt
      split
      · exact (rest_lt ho).trans (hm.trans_le (hc.each r hr))
      exact hm.trans_le (hc.each r hr)
    · rw [Hidden];exact .inr (.inl ⟨ha,.inl h⟩)
    · rcases hidden_app.mp h with he|he
      · rw [Hidden];exact .inr (.inl ⟨ha,.inr (hidden_cut he)⟩)
      split at he
      · rw [Hidden];exact .inr (.inr he)
      exact he
    exact False.elim h

theorem Hidden.excess : ∀ {t}, Hidden a s b t → Excess a b t
  | z,h => False.elim h
  | psi w y c,h => by
    rw [Hidden] at h
    rcases h with ⟨ha,_,hb⟩|⟨ha,h|h⟩|h
    · exact ⟨y,comps_psi_mem_of ha.not_gt (.inl rfl),hb⟩
    · obtain ⟨x,hx,hb⟩ := Hidden.excess h
      exact ⟨x,comps_psi_mem_of ha.not_gt (.inr (.inr (.inl hx))),hb⟩
    · obtain ⟨x,hx,hb⟩ := Hidden.excess h
      exact ⟨x,comps_psi_mem_of ha.not_gt (.inr (.inl hx)),hb⟩
    obtain ⟨x,hx,hb⟩ := Hidden.excess h
    exact ⟨x,by rw [comps];exact List.mem_append_right _ hx,hb⟩

#print axioms hidden_power
end Walk
end Ytosk.Inverse.Extension

