import Inverse.VaultSeedAscent

/-! # No subscript between the base and the target is fixed -/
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

variable {V G X Y : T}
theorem move_small (hg : isOT G = true) (hx : isOT X = true) (hl : X < omega (succ G)) :
    X < add (omega G) X := by
  obtain ⟨a,b,he,hf⟩ := omega_succ_form hg
  have ho := isOT_omega hg
  rw [he] at ho ⊢
  rw [show succ G = app G one by rfl,hf] at hl
  cases X with
  | z => rw [add_z_right];exact z_lt_psi _ _ _
  | psi t y c =>
    have hh : psi t y z ≤ psi a b z := by
      rcases psi_lt_psi_z_iff.mp hl with ht|⟨rfl,ht⟩
      · exact le_of_lt (psi_lt_psi_z_iff.mpr (.inl ht))
      exact psi_le_psi_arg (lt_succ_iff.mp ht)
    have ha := isOT_add ho hx
    rw [add_psi_psi,if_neg hh.not_gt,add_z_left] at ha ⊢
    exact lt_app_right (x:=psi a b z) ha (by simp)

theorem move_index (hv : isOT V = true) (hg : isOT G = true)
    (hx : isOT X = true) (hl : V ≤ X) (hu : X < target V G) :
    X < shf V (level V G) X := by
  have hs : isOT (level V G) = true := isOT_add hv (isOT_omega hg)
  have hvs : V < level V G := by
    obtain ⟨a,b,he⟩ := omega_psi_form G
    rw [level,he];exact lt_add_principal _ _ _
  have he := add_sub_cancel' hv hx hl
  have ho := isOT_sub_sfx hx V
  have hlt : sub X V < omega (succ G) := by
    by_contra! h
    exact hu.not_ge ((add_le_add_left V h).trans_eq he)
  have hc := move_small hg ho hlt
  have hm := hc.trans_le (add_le_add_left (omega G) (le_sh hv hs hvs.le ho))
  have hh := add_lt_add_left V hm
  rw [he,← add_assoc'] at hh
  exact hh

#print axioms move_index

end Indirect
end Ytosk.Inverse.ThirdRow

