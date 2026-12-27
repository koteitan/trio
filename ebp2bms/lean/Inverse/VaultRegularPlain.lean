import Inverse.VaultRegularExtend

/-! # The direct case without an upgrade needs only standard outputs -/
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

open ThirdRow CountedRoot ALbC
theorem plain (good : Terms) (h : ThirdRow.Case M r L)
    (hg : Good3 M (valuation M)) (hp : par M 0 (r+L) = some r)
    (hu : ∀ i, upg M i ≠ some (r+L)) (k : Nat) :
    Good3 (expand M (k+2)) (valuation (expand M (k+2))) ∧
      (valuation (expand M (k+2))).o r < (valuation M).o r := by
  have hl := h.len
  have hx : r+L < M.length := by omega
  have hh := par1_entry_lt h.one
  have hb : col M (r+L) ≠ bump M r := by
    intro he
    have := e1_of_col (show col M (r+L) = (entry M 0 r+1,entry M 1 r,1) from he)
    omega
  have hcnt := counted_r_x hl h.pos hp hu hb
  have hc : r+L ∈ CL M r := List.mem_filter.mpr
    ⟨mem_children_iff.mpr ⟨hx,hp⟩,decide_eq_true hcnt⟩
  obtain ⟨K,hk⟩ : ∃ K, CL M r = K ++ [r+L] :=
    ⟨_,split_last_max _ _ (cl_sorted M r) hc (fun d hd => by
      have := (mem_children (cl_mem_children hd)).2;omega)⟩
  obtain ⟨hX,hJ⟩ := sInvXJ_std h.std.1 h.std.2
  obtain ⟨_,hr⟩ := rk_std h.std.1 h.std.2
  let V := (valuation M).v r
  let B := t2B V (valuation M) K
  let S := (valuation M).v (r+L)
  have hf : sh V (succ V) B = B :=
    t_sigmaB hX hJ (consistent h.std.1 h.std.2) hg hr hp hx h.heights.2 hh h.heights.1
      (fun i he => (hu i he).elim) hk
  obtain ⟨hB,hb',ho⟩ := original h hg hk
  have ht := (good _ (Sibling.take (i:=r+L) h.std)).ot_o
  obtain ⟨hw,hw'⟩ := initial h hg ht hk hf
  have hs := CountedRoot.sub h hg
  have hks (i : Nat) : addN V i < S := by unfold S;rw [hs];exact app_natT_lt_add_w V i
  have hv := hg.ot_v _ (Local.source h).size
  have hx' := hg.ot_o _ (Local.source h).size
  rw [ho] at hx'

  have hd (m : Nat) : Dec (expand M (m+2)) r := by
    have hN := h.standard_step (m+2)
    have C := consistent hN.1 hN.2
    obtain ⟨_,R⟩ := rk_std hN.1 hN.2
    rw [Dec,cvals_eq_mapC C,h.gexp]
    rw [h.gexp] at C R
    exact directDec h.std.1 h.std.2 (consistent h.std.1 h.std.2) hg hr h.nz h.last_row
      h.len h.par hp hu hk (by omega : 2 ≤ m+2) C R
  induction k with
  | zero =>
    have gp := single good h hg
    have hu' : (valuation (expand M 2)).o r < (valuation M).o r := by
      rw [level h hg hp hu hk (n:=0) gp,ho,show 0+1=1 by rfl,h.one_step]
      exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,below hb' hw (hks 1) hB
        (hw'.trans_lt (lt_app_of (by simp)))⟩)
    exact ⟨extend good h hg gp ⟨hd 0,hu'.le⟩,hu'⟩
  | succ k ih =>
    obtain ⟨gp,hlp⟩ := ih
    have hP := h.standard_step (k+2)
    have hl' := (Local.recut h (by omega : 2 ≤ k+2)).size
    have hc' := o_cl_eq (consistent hP.1 hP.2) gp hl'
    have H : OrderProof.Scene M (expand M (k+2)) r L r (k+2) := ⟨h,hp,by omega,rfl⟩
    have hpo := gp.ot_o _ hl'
    rw [hc',H.root] at hpo hlp
    rw [ho,psi_lt_psi_z_iff] at hlp
    have ht' := (hlp.resolve_left (lt_irrefl _)).2
    have hsh := isOT_shTop hv (isOT_succ hv) (lt_succ_self V) hpo le_rfl
    rw [shf_self] at hsh
    have hlt := sh_lt_sh hv (isOT_succ hv) (lt_succ_self V).le (isOT_arg hpo) (isOT_arg hx') ht'
    rw [CountedRoot.fixed hv hs hf] at hlt
    have hu' : (valuation (expand M (k+3))).o r < (valuation M).o r := by
      rw [level h hg hp hu hk (n:=k+1) gp,ho]
      unfold t2W1
      rw [H.root]
      exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,below hb' hsh (hks 1) hB hlt⟩)
    exact ⟨extend good h hg gp ⟨hd (k+1),hu'.le⟩,hu'⟩

#print axioms plain

end Ytosk.Inverse.Regularity

