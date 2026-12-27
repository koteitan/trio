import Inverse.VaultSeedMoving

/-! # No shift-fixed term separates two terms joined by a route -/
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

variable {V G X Y B : T}

theorem less_arg (h : psi a b c ≤ psi a y t) : b ≤ y :=
  le_of_not_gt fun ht => h.not_gt (T.psi_lt_psi.mpr (.inr (.inl ⟨rfl,ht⟩)))

theorem Route.no_fixed (hd : Route V G X Y) (hv : isOT V = true) (hg : isOT G = true)
    (ho : isOT B = true) (hf : sh V (level V G) B = B) (hl : Y ≤ B) (hu : B < X) : False := by
  induction hd generalizing B with
  | @leaf t y c ht hv' hlt =>
    cases B with
    | z => exact hl.not_gt (z_lt_psi _ _ _)
    | psi a b u =>
      have ha : V < a := hv'.trans_le (lev_le_of_le hl)
      have h := (psi_lt_psi_z_iff.mp hu).resolve_right (fun h => T.not_lt_z _ h.2)
      rw [sh_psi_gt ha] at hf
      exact (move_index hv hg (isOT_sub ho) ha.le h).ne (psi.inj hf).1.symm
  | @index x y b c hy hh _ ih =>
    cases B with
    | z => exact hl.not_gt (z_lt_psi _ _ _)
    | psi a b u =>
      have hya : y ≤ a := lev_le_of_le hl
      have hle := hh.trans_le (lev_le_of_le hya)
      have ha := hle.trans (lev_lt_of_ne_z (by intro h;rw [h] at hle;exact T.not_lt_z _ hle))
      have h := (psi_lt_psi_z_iff.mp hu).resolve_right (fun h => T.not_lt_z _ h.2)
      have hs : isOT (level V G) = true := isOT_add hv (isOT_omega hg)
      have hvs : V < level V G := by
        obtain ⟨a,b,he⟩ := omega_psi_form G
        rw [level,he];exact lt_add_principal _ _ _
      rw [sh_psi_gt ha,shf_eq_sh hv hs hvs hle] at hf
      exact ih (isOT_sub ho) (psi.inj hf).1 hya h
  | @arg a x y c ha _ _ ih =>
    cases B with
    | z => exact hl.not_gt (z_lt_psi _ _ _)
    | psi d b u =>
      have had : a ≤ d := lev_le_of_le hl
      obtain ⟨rfl,hb⟩ := (psi_lt_psi_z_iff.mp hu).resolve_left had.not_gt
      rw [sh_psi_gt ha] at hf
      exact ih (isOT_arg ho) (psi.inj hf).2.1 (less_arg hl) hb
  | @sum a b x y _ _ ih =>
    cases B with
    | z => exact hl.not_gt (z_lt_psi _ _ _)
    | psi d e u =>
      have had : a ≤ d := lev_le_of_le hl
      have hd := (T.psi_lt_psi.mp hu).resolve_left had.not_gt
      have he : d = a := hd.elim And.left And.left
      subst d
      obtain ⟨_,rfl,hu'⟩ := hd.resolve_left (fun h => (less_arg hl).not_gt h.2)
      have hl' : y ≤ u := le_of_not_gt fun h =>
        hl.not_gt (T.psi_lt_psi.mpr (.inr (.inr ⟨rfl,rfl,h⟩)))
      exact ih (isOT_app_right (x:=psi a e z) (y:=u) ho) (unfurl (B:=psi a e z) (X:=u) hf) hl' hu'

#print axioms Route.no_fixed

end Indirect
end Ytosk.Inverse.ThirdRow

