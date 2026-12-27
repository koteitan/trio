import Inverse.VaultRegularUpgrade

/-! # Child order when the intervening column is counted -/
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


open ThirdRow OrderProof
open Thin.Proved.Ytosk.V3Main.SeedPF
variable {K : List Nat}
variable (h : ThirdRow.Case M r L) (hp : par M 0 (r+L) = some q) (hne : q ≠ r)
  (hk : CL M r = K ++ [q])
  (I : Thin.Basic M (valuation M) rk) (C : Thin.Context M (valuation M) rk)
include h hp hne hk I C

theorem middleDec (gp : Good3 (expand M (n+1)) (valuation (expand M (n+1)))) :
    Dec (expand M (n+2)) r := by
  have hs := h.standard_step (n+2)
  have hs' := h.standard_step (n+1)
  have hN := consistent hs.1 hs.2
  have hP := consistent hs'.1 hs'.2
  obtain ⟨_,rn⟩ := rk_std hs.1 hs.2
  obtain ⟨_,rp⟩ := rk_std hs'.1 hs'.2
  have hl := h.len
  have hq := par_lt _ _ _ _ hp
  have hpos := h.pos
  have H : Scene M (expand M (n+2)) r L q (n+2) := ⟨h,hp,by omega,rfl⟩
  have hv := (levels H I.good hne).2
  rw [Dec,cvals_eq_mapC hN,h.gexp]
  rw [h.gexp] at rn hN hv
  rw [h.gexp] at rp hP gp
  obtain ⟨ha,he,_,_,ho,_⟩ := qn_frameV3 h.std.1 h.std.2 I C h.nz h.last_row hl h.par hp hne hk
    (by omega : 2 ≤ n+2) hN rn hP gp rp
  rw [ha,List.map_append,List.map_congr_left he,List.map_singleton]
  have hd := (cl_vals I.cons I.good (Local.source h).size).2
  rw [hk,List.map_append,List.map_singleton] at hd
  apply pairwise_snoc_lower hd
  rw [ho,o_cl_eq I.cons I.good (by omega : q < M.length)]
  exact (psi_lt_psi_z_iff.mpr (.inl hv)).le

#print axioms middleDec

end Ytosk.Inverse.Regularity

