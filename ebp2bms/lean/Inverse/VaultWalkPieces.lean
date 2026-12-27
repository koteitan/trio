import Inverse.VaultWalkHidden

/-! # Pull the hidden argument through sums and a normalization step -/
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

variable {L : List T}

theorem hidden_app : ∀ {t u}, Hidden a s b (app t u) ↔ Hidden a s b t ∨ Hidden a s b u
  | z,_ => by simp [app,Hidden]
  | psi w y c,u => by rw [app_psi,Hidden,hidden_app,Hidden];tauto

theorem hidden_add : ∀ {t u}, Hidden a s b (add t u) → Hidden a s b t ∨ Hidden a s b u
  | z,u,h => .inr h
  | psi w y c,z,h => .inl h
  | psi w y c,psi v x r,h => by
    rw [add_psi_psi] at h
    split at h
    · exact .inr h
    rw [Hidden] at h
    rcases h with h|h|h
    · left;rw [Hidden];exact .inl h
    · left;rw [Hidden];exact .inr (.inl h)
    rcases hidden_add h with h|h
    · left;rw [Hidden];exact .inr (.inr h)
    exact .inr h

theorem hidden_sum (ho : ∀ t ∈ L, isOT t = true) (he : Hidden a s b (sumN L)) :
    ∃ t ∈ L, Hidden a s b t := by
  induction L using List.reverseRecOn with
  | nil => exact False.elim he
  | append_singleton L t ih =>
    have hl (u) (hu : u ∈ L) := ho u (by simp [hu])
    rw [sumN_snoc,sf_ot (isOT_add (isOT_sumN _ hl) (ho t (by simp)))] at he
    rcases hidden_add he with hg|hg
    · obtain ⟨u,hu,he⟩ := ih hl hg
      exact ⟨u,by simp [hu],he⟩
    exact ⟨t,by simp,hg⟩

theorem hidden_cut (h : Hidden a s b (split y t).1) : Hidden a s b y := by
  have hh := hidden_app.mpr (Or.inl h : Hidden a s b (split y t).1 ∨ Hidden a s b (split y t).2)
  rwa [split_app] at hh

theorem hidden_step (ho : isOT (psi w y z) = true) (hv : a ≤ v)
    (hh : Hidden a s b (step v u w y z)) : Hidden a s b u ∨ Hidden a s b (psi w y z) := by
  rw [step] at hh
  split at hh
  · rename_i ht
    have hw : a ≤ w := hv.trans (lev_le_of_le (le_of_lt (show psi v z z < psi w y z from ht.2)))
    right
    rw [H_eq ho,hidden_app] at hh
    rcases hh with hh|hh
    · rw [Hidden];exact .inr (.inl ⟨hw,.inr (hidden_cut hh)⟩)
    split at hh
    · exact False.elim hh
    exact hh
  exact hidden_add hh

#print axioms hidden_step
end Walk
end Ytosk.Inverse.Extension

