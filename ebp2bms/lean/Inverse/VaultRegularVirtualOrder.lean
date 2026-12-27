import Inverse.VaultRegularVirtual

/-! # Child order when the penultimate column points to the last -/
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


open ThirdRow LB ALbE
open Thin.Proved.Ytosk.V3Main.SeedPF
open Thin.Proved.Ytosk.ALbU
variable (h : ThirdRow.Case M r L) (hp : par M 0 (r+L) = some r)
  (hu : upg M (r+L-1) = some (r+L))
  (I : Thin.Basic M (valuation M) rk) (C : Thin.Context M (valuation M) rk)
include h hp hu I C

theorem virtualDec (gp : Good3 (expand M (n+1)) (valuation (expand M (n+1)))) :
    Dec (expand M (n+2)) r := by
  have hs := h.standard_step (n+2)
  have hs' := h.standard_step (n+1)
  have hN := consistent hs.1 hs.2
  have hP := consistent hs'.1 hs'.2
  obtain ⟨_,rn⟩ := rk_std hs.1 hs.2
  obtain ⟨_,rp⟩ := rk_std hs'.1 hs'.2
  obtain ⟨hc,hr,hg,_⟩ := upg_T_ctx h.std.1 h.std.2 I C h.nz h.last_row h.len h.par hp hu
  have hl := h.len
  have hpos := h.pos
  have htop := topP_sv hl I.z2 I.z1 h.par hp hu
  have hch := (sv_children_ctxV3 h.std.1 h.std.2 I C hl h.par hp hu hc).2.2
  rw [Dec,cvals_eq_mapC hN,h.gexp]
  rw [h.gexp] at rn hN
  rw [h.gexp] at rp hP gp
  obtain ⟨ha,hv,_,ho,_⟩ := sv_frameV3 h.std.1 h.std.2 I C h.nz h.last_row hl h.par hp hu htop
    (by omega : 2 ≤ n+2) hN rn hP gp rp hc hg hr
  rw [ha,List.map_append,List.map_congr_left hv,List.map_singleton]
  have hd := (cl_vals hc hg (by rw [lenT hl];omega : r < (M.take (r+L)).length)).2
  refine List.pairwise_append.mpr ⟨hd,by simp,?_⟩
  intro t ht b hb
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
  obtain ⟨_,he⟩ := o_psi_sub hc (mem_children (cl_mem_children hd)).2
  rw [List.mem_singleton.mp hb,ho,he,sf_ot (hg.ot_v _ (mem_children (cl_mem_children hd)).2)]
  exact (psi_lt_psi_z_iff.mpr (.inl (hch d (cl_mem_children hd)))).le

#print axioms virtualDec

end Ytosk.Inverse.Regularity

