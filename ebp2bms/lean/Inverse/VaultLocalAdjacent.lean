import Inverse.VaultLocalQuiet

/-! # Adjacent pivot and leaf, including a backward upgrade -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Local
open WfQrL1 (glueQ glueQ_o_ge glueQ_v_ge glueQ_o_dep glueQ_v_dep glueQ_o_lt glueQ_v_lt)
variable {a b w μ : T}
variable (h : Case M r L d) (hn : 2 ≤ n)
include h

open WfQrL4 V3Main.SeedPF

theorem adjacent (hg : Good3 M (valuation M)) (hp : par M 0 (r+L) = some r)
    (hL : L = 1) :
    ∃ s, isOT s = true ∧ s ≤ (valuation M).v r ∧
      (valuation (expand M 2)).o (r+L) = psi s z z := by
  subst L
  have I := h.inv
  have hl := h.len
  have hc := consistent h.std.1 h.std.2
  have hr : r < M.length := by omega
  have hs := Sibling.take (i:=r+1) h.std
  have hc' := consistent hs.1 hs.2
  obtain ⟨rk,hrk⟩ := rk_std hs.1 hs.2
  have ht : r+1 = (M.take (r+1)).length := by rw [List.length_take];omega
  have he : r < (M.take (r+1)).length := by omega
  have hv : isOT ((valuation (M.take (r+1))).v r) = true ∧
      (valuation (M.take (r+1))).v r ≤ (valuation M).v r := by
    rw [(hc' _ he).2,vRhs,entry_take M 1 (by omega)]
    split
    · exact ⟨rfl,z_le _⟩
    rename_i h1
    obtain ⟨m,hm⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero h1)
    have hm' : par (M.take (r+1)) 1 (r+0) = some m := by
      exact (par_take M (k:=r+1) 1 r (by omega)).trans hm
    have hmr := par_lt _ _ _ _ hm
    have hvm := base_v_read h.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hc hg hc' hrk
      hmr.le (Nat.zero_lt_succ 0) (.inl hm')
    have ho := hg.ot_v m (hmr.trans hr)
    obtain ⟨rk',hr'⟩ := rk_std h.std.1 h.std.2
    rw [entry_take M 2 (by omega),lower_root h hp,if_pos rfl,par_take M 1 r (by omega),
      hm,upg_last_none ht]
    change isOT (sf (add ((valuation (M.take (r+1))).v m) one)) = true ∧ _
    simp only [vOpt,← hvm,add_one_eq_succ ho,sf_ot (isOT_succ ho)]
    exact ⟨isOT_succ ho,succ_le_of_lt (v_par1_lt hc hg hr' _ _ _ le_rfl hr h1 hm)⟩
  refine ⟨_,hv.1,hv.2,?_⟩
  have hn : children (M.take (r+1)) r = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro j hj
    obtain ⟨_,_⟩ := mem_children hj
    omega
  rw [at_two h hg,(hc' _ he).1,oRhs,hn,List.map_nil]
  exact sf_ot (WfQrL10.isOT_om hv.1)

theorem adjacent_le (hg : Good3 M (valuation M)) (hp : par M 0 (r+L) = some r)
    (hL : L = 1) : (valuation (expand M 2)).o r ≤ (valuation M).o r := by
  obtain ⟨s,hs,hv,he⟩ := adjacent h hg hp hL
  have hl := h.len
  have hr := par_lt _ _ _ _ hp
  have hc := consistent h.std.1 h.std.2
  have hk : children M r = [r+L] := by
    rw [children_split_x hl (mem_children_iff.mpr ⟨by omega,hp⟩)]
    have hn : (children M r).filter (fun i => decide (i < r+L)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i hi
      have := (mem_children hi).1
      simp;omega
    rw [hn,List.nil_append]
  have hx := o_last_t1 hl hc hg h.par (by have := par1_entry_lt h.par;omega) h.zero
  have ht := partial_step h (le_refl 2)
  have ho := hg.ot_v r (by omega)
  have hu := WfQrL10.isOT_om (isOT_succ ho)
  have hs' := WfQrL10.isOT_om hs
  rw [(ht r hr).1,(hc r (by omega)).1,oRhs,oRhs,hk,List.map_singleton,List.map_singleton,
    Lift.clean h.zero,Lift.clean h.zero,frozen h ht,he,hx,sumN_single hs',sumN_single hu,
    sf_psi_spArg ho hs',sf_psi_spArg ho hu,spArg_single,spArg_single,step_leaf,step_leaf,
    add_z_left,add_z_left]
  exact psi_arg_le (psi_lt_psi_z_iff.mpr (.inl (hv.trans_lt (lt_succ_self _)))).le

#print axioms adjacent_le
end Local
end Ytosk.Inverse.Pivot
