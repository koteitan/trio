import Inverse.VaultSeedFront

/-! # When the final index is low the normalization choice ignores its value -/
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

def base (B C s : T) := if B ≤ C then (split C (psi (succ s) z z)).1 else B

theorem normalize (hv : V < s) (ht : t ≤ s)
    (ho : isOT (psi s (app C (psi t z z)) z) = true)
    (hh : ∀ w ∈ summands B, psi s (app C (psi t z z)) z ≤ w) :
    step V B s (app C (psi t z z)) z =
      app (base B C s) (psi s (app C (psi t z z)) z) := by
  have pos (a : T) : a < app a (psi t z z) := by
    simpa using app_lt_app_left a (z_lt_psi t z z)
  unfold base step
  by_cases hl : B ≤ C
  · have hu : psi t z z < psi (succ s) z z :=
      psi_lt_psi_z_iff.mpr (.inl (ht.trans_lt (lt_succ_self _)))
    rw [if_pos hl,if_pos ⟨hl.trans_lt (pos C),psi_lt_psi_z_iff.mpr (.inl hv)⟩,H_eq ho,
      WfQrL3.split_app_low (show head (psi t z z) < _ from hu) (by simp),
      if_neg ((z_le _).trans_lt (pos _)).ne']
  have hu : psi t z z < psi s (app C (psi t z z)) z := by
    rcases ht.eq_or_lt with rfl|ht
    · exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(z_le _).trans_lt (pos C)⟩)
    exact psi_lt_psi_z_iff.mpr (.inl ht)
  have he := app_lt_of_lt_hi (lt_of_not_ge hl) (fun w hw => (hh w hw).not_gt)
    (.inr (show head (psi t z z) < _ from hu))
  rw [if_neg hl,if_neg (fun h => he.not_gt h.1),step_add hh]

theorem unfurl (hf : sh V (level V G) (app B X) = app B X) :
    sh V (level V G) X = X := by
  induction B with
  | z => exact hf
  | psi a b c _ _ ih =>
    change sh V (level V G) (psi a b (app c X)) = psi a b (app c X) at hf
    by_cases h : V < a
    · rw [sh_psi_gt h] at hf; exact ih (psi.inj hf).2.2
    rw [sh_psi_le h] at hf;exact ih (psi.inj hf).2.2

theorem wrap (h : Route V G X Y) (hv : V < s)
    (hf : sh V (level V G) (app B (psi s (app C X) z)) = app B (psi s (app C X) z)) :
    Route V G (app B (psi s (app C X) z)) (app B (psi s (app C Y) z)) := by
  have he := unfurl hf
  rw [sh_psi_gt hv] at he
  exact prepend (.arg hv (psi.inj he).1 (prepend h (psi.inj he).2.1)) hf

#print axioms normalize
#print axioms wrap

end Indirect
end Ytosk.Inverse.ThirdRow

