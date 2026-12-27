import Inverse.VaultLayersFirst

/-! # Keeping the shortened copy when a parent is removed by normalization -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Layers
open Short (Band Between)
open ThirdRow.Rising (Wrapped high_tail plain expose expose_ok erase)
variable {B X : T}


def allow (B X s c : T) :=
  match c with
  | psi _ y _ => decide (last y = B → Om (succ s) ≤ X)
  | _ => false

def pass (B X a x s c t : T) :=
  isOT (app x c) && decide (cof c = Cof.omega) &&
    (Short.passive a x c t || expose a x c t || (allow B X s c && erase a x s c t))

theorem through (he : pass B X a x s c t = true) (ht : isOT t = true)
    (hn : 1 ≤ n) (h : Layer B X s c b n) :
    isOT (app x b) = true ∧ Layer B X a t (sf (psi a (sf (add x b)) z)) n := by
  simp only [pass,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨ho,hc⟩,he⟩ := he
  have hg := h.band (isOT_app_right ho)
  have hz : c ≠ z := by rintro rfl;contradiction
  have hv := (Normal.omega_ot ho ((cof_app x hz).trans hc) (n+1)).1
  rw [fs_app _ hz] at hv
  have hx := (hg.before x hv).ot
  refine ⟨hx,?_⟩
  have hb : ∃ d m, b = psi d m z := by
    obtain ⟨d,m,_,he,_⟩ := h
    exact ⟨_,_,he⟩
  rcases he with (he|he)|⟨ha,he⟩
  · exact of_wrapped (plain he ht hg hb) ht hn
  · exact of_wrapped (expose_ok he ht hn hg hb) ht hn
  obtain ⟨d,u,rfl,rfl,hd,hu,hm⟩ := h
  simp only [erase,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨_,rfl⟩,_⟩,hs⟩,hl⟩,hh⟩,_⟩ := he
  have hl' : spArg a z x < u := lt_of_lt_of_le hl (((Nested.increasing hd).monotone hn).trans hu.low)
  have hh' : Om a < psi s u z :=
    (le_psi_sub hs).trans_lt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(z_le _).trans_lt hl'⟩))
  have hhi := hm (Om (succ s)) (of_decide_eq_true ha) hh
  rw [add_eq_app hx,sf_ot hx,sf_psi_spArg (isOT_sub ht) hx,spArg_app]
  change Layer B X a _ (psi a (step a (spArg a z x) s u z) z) n
  rw [step,if_pos ⟨hl',hh'⟩,H_of_high (isOT_sub (isOT_app_right ho)) (fun q hq => (hhi q hq).not_gt)]
  exact ⟨_,_,rfl,rfl,hd,hu,hm⟩

#print axioms through
end Layers
end Ytosk.Inverse.Horizontal
