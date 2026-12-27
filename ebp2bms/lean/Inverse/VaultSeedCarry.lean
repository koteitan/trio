import Inverse.VaultSeedCriterion

/-! # A low final summand survives one more normalization at the same level -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
open Extension Extension.Walk V3Main.SeedPF ACpF

variable {V G X Y B C : T}

def EndAt (V G s X Y : T) : Prop :=
  (∃ C t t' x y, X = app C (psi t x z) ∧ Y = app C (psi t' y z) ∧ t ≤ s ∧ t' ≤ s) ∧
  (sh V (level V G) X = X → Route V G X Y)

theorem low_norm (hv : v ≤ s) (ht : t ≤ s)
    (ho : isOT (psi s (app C (psi t x z)) z) = true)
    (hh : ∀ w ∈ summands B, psi s (app C (psi t x z)) z ≤ w) :
    step v B s (app C (psi t x z)) z =
      app (base B C s) (psi s (app C (psi t x z)) z) := by
  have pos (a : T) : a < app a (psi t x z) := by
    simpa using app_lt_app_left a (z_lt_psi t x z)
  unfold base step
  by_cases hl : B ≤ C
  · have hu : psi t x z < psi (succ s) z z :=
      psi_lt_psi_z_iff.mpr (.inl (ht.trans_lt (lt_succ_self _)))
    have hh' := (le_psi_sub hv).trans_lt (psi_lt_psi_z_iff.mpr
      (.inr ⟨rfl,(z_le _).trans_lt (pos C)⟩))
    rw [if_pos hl,if_pos ⟨hl.trans_lt (pos C),hh'⟩,H_eq ho,
      WfQrL3.split_app_low (show head (psi t x z) < _ from hu) (by simp),
      if_neg ((z_le _).trans_lt (pos _)).ne']
  have hu : psi t x z < psi s (app C (psi t x z)) z := by
    rcases ht.eq_or_lt with rfl|ht
    · apply psi_lt_psi_z_iff.mpr
      right
      refine ⟨rfl,comps_lt ho x ?_⟩
      rw [comps_app]
      exact List.mem_append_right _ (comps_psi_mem_of (lt_irrefl _) (.inl rfl))
    exact psi_lt_psi_z_iff.mpr (.inl ht)
  have he := app_lt_of_lt_hi (lt_of_not_ge hl) (fun w hw => (hh w hw).not_gt)
    (.inr (show head (psi t x z) < _ from hu))
  rw [if_neg hl,if_neg (fun h => he.not_gt h.1),step_add hh]

theorem EndAt.up (h : EndAt V G s X Y) (hvs : V < s) (hv : v ≤ s)
    (ho : isOT (psi s X z) = true) (ho' : isOT (psi s Y z) = true)
    (hh : ∀ w ∈ summands B, psi s X z ≤ w)
    (hh' : ∀ w ∈ summands B, psi s Y z ≤ w) :
    EndAt V G s (step v B s X z) (step v B s Y z) := by
  obtain ⟨⟨C,t,u,x,y,rfl,rfl,ht,hu⟩,hr⟩ := h
  rw [low_norm hv ht ho hh,low_norm hv hu ho' hh']
  refine ⟨⟨_,s,s,_,_,rfl,rfl,le_rfl,le_rfl⟩,fun hf => ?_⟩
  have he := unfurl hf
  rw [sh_psi_gt hvs] at he
  exact prepend (.arg hvs (psi.inj he).1 (hr (psi.inj he).2.1)) hf

#print axioms EndAt.up

end Indirect
end Ytosk.Inverse.ThirdRow

