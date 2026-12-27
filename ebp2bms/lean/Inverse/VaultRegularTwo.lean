import Inverse.VaultRegularBefore

/-! # The first copy when the copied block has an interior -/
namespace Ytosk.Inverse.Regularity
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

open Truncation (Outputs)
open Pivot Pivot.Local
variable (h : Pivot.Case M r L d)

include h
theorem two (hg : Good3 M (valuation M)) (ht : Outputs (M.take (r+L)))
    (ho : Outputs (expand M 2)) (hL : 1 < L) (hi : i < r+L) : Dec (expand M 2) i := by
  have I := h.inv
  have hl := h.len
  have hs : standard (expand M 2) := ⟨.exp _ h.std.1,expand_ne_SRO h.std.1 _⟩
  have hs' := Sibling.take (i:=r+L) h.std
  obtain ⟨_,R⟩ := rk_std hs.1 hs.2
  obtain ⟨_,R'⟩ := rk_std hs'.1 hs'.2
  have hp := child_succ h.anc (by omega)
  have hp' := par1_of_child hp (e1_child_r hl I.r0p I.sibDec h.par (mem_children_iff.mpr ⟨by omega,hp⟩))
  have hc := consistent hs'.1 hs'.2
  have hm := consistent h.std.1 h.std.2
  have hv := base_v_read h.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hm hg hc R'
    (le_refl r) hL (.inl (by rw [par_take _ _ _ (by omega)];exact hp'))
  have hr : r < (M.take (r+L)).length := by rw [lenT hl];omega
  obtain ⟨y,hy⟩ := o_psi_sub hc hr
  rw [← hv,sf_ot (hg.ot_v _ (by omega))] at hy
  refine earlierList h hg le_rfl ?_ ⟨y,(at_two h hg).trans hy⟩
    (of_decide_eq_true (initial_zero h hg ht)) hi
  intro j hj
  have hj' : j < (expand M 2).length := by rw [h.step,len_N h.len (by omega)];simp;omega
  have C := consistent hs.1 hs.2
  exact ⟨⟨ho j hj',o_psi_form C hj'⟩,ot_v_of_o C R ho _ hj'⟩

theorem many (hg : Good3 M (valuation M)) (ht : Outputs (M.take (r+L)))
    (ho : ∀ m, Outputs (expand M (m+3))) (hi : i < r+L) (k : Nat) :
    Dec (expand M (k+3)) i := by
  have hc := check h hg (initial_zero h hg ht) (k:=k) (fun j _ => by
    rw [Nat.zero_add];exact valid_of_outputs h (ho j))
  rw [Nat.zero_add] at hc
  exact earlierList h hg (by omega) hc.1 (seed_form h hg _) hc.2 hi

#print axioms two
#print axioms many

end Ytosk.Inverse.Regularity

