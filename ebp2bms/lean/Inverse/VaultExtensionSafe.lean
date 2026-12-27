import Inverse.VaultExtensionPair
import Ytosk.V3StepOT

/-! # Exact component bounds when adding a counted child
For a horizontal or downward edge the new frame is automatic. For an upward
edge, only components of the child's argument and (if retained) index matter.
-/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

def Safe (a B s y : T) : Prop :=
  a < s →
    (∀ g ∈ comps a y, g ≤ step a B s y z) ∧
    (step a B s y z ≠ y → ∀ g ∈ comps a s, g ≤ step a B s y z)

theorem safe_of {B : T} (hc : isOT (psi s y z) = true)
    (hx : isOT (psi a (step a B s y z) z) = true) : Safe a B s y := by
  intro hs
  have hn : ¬ lt s a = true := hs.not_gt
  refine ⟨comps_le_step_of_ot hx hc hn,fun he g hg => (comps_lt hx _ ?_).le⟩
  have hm : g ∈ comps a (psi s y z) := by rw [comps_psi_z_of_ge hn];simp [hg]
  unfold step at he ⊢
  split_ifs at he ⊢ with ht
  · rw [H_eq hc] at he ⊢
    by_cases hlo : (split y (psi (succ s) z z)).2 = z
    · have hh := split_app (psi (succ s) z z) y
      rw [hlo] at hh
      rw [if_pos hlo] at he
      exact (he hh).elim
    rw [if_neg hlo,comps_app];exact List.mem_append_right _ hm
  obtain ⟨P,hP⟩ := add_single_eq_app s y B
  rw [hP,comps_app];exact List.mem_append_right _ hm

theorem safe_step {B : T} (ho : isOT (psi a B z) = true)
    (hc : isOT (psi s y z) = true) (hb : ∀ q ∈ summands B, psi s y z ≤ q)
    (h : Safe a B s y) : isOT (psi a (step a B s y z) z) = true := by
  rcases lt_or_ge a s with hs|hs
  · apply ot_parent_small (isOT_sub ho) (isOT_step (isOT_arg ho) hc)
    obtain ⟨hy,ht⟩ := h hs
    by_cases he : step a B s y z = y
    · rw [he] at hy ⊢;exact hy
    have hn : ¬ lt s a = true := hs.not_gt
    have hcs : ∀ g ∈ comps a (psi s y z), g ≤ step a B s y z := by
      intro g hg
      rw [comps_psi_z_of_ge hn] at hg
      simp only [List.mem_cons,List.mem_append] at hg
      rcases hg with rfl|hg|hg
      · exact y_le_step hc hb hn
      · exact hy _ hg
      exact ht he _ hg
    intro g hg
    unfold step at hg
    split at hg
    · rw [H_eq hc,comps_app] at hg
      rcases List.mem_append.mp hg with hh|hh
      · apply hy
        have h' := List.mem_append_left (comps a (split y (psi (succ s) z z)).2) hh
        rwa [← comps_app,split_app] at h'
      split at hh
      · simp [comps] at hh
      exact hcs _ hh
    rw [step_add hb,comps_app] at hg
    rcases List.mem_append.mp hg with hh|hh
    · exact (comps_lt ho g hh).le.trans (lt_step hc z).le
    exact hcs _ hh
  apply step_ot_of_le' ho hc hb
  · rw [comps_nil_of_le (isOT_sub hc) hs];simp
  intro hn
  have he : s = a := le_antisymm hs (le_of_not_gt hn)
  subst s
  exact fun g hg => (comps_lt hc g hg).le.trans (y_le_step hc hb hn)

#print axioms safe_of
#print axioms safe_step
end Ytosk.Inverse.Extension
