import Inverse.VaultLocalSeed
import Ytosk.V3T0FO

/-! # With no upgrade lost on deletion, the initial argument is the pre-state -/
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

theorem quiet (hg : Good3 M (valuation M)) (hp : par M 0 (r+L) = some r)
    (hu : upg M (r+L-1) = none) :
    (valuation (expand M 2)).o (r+L) =
      psi ((valuation M).v r)
        (preState M (valuation M) r ((children M r).filter fun i => decide (i < r+L))) z := by
  have I := h.inv
  have hl := h.len
  have hc := consistent h.std.1 h.std.2
  have hr := par_lt _ _ _ _ hp
  have hrM : r < M.length := by omega
  have hs := Sibling.take (i:=r+L) h.std
  have hc' := consistent hs.1 hs.2
  obtain ⟨rk,hm⟩ := rk_std hs.1 hs.2
  have ha := chg_off hl hc hg hc' hm
  have hv := (ha r hr).2 (fun he =>
    not_depX_v_r1 hl I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h.par h.zero (dependency h hp hu he))
  let K := (children M r).filter (fun i => decide (i < r+L))
  have hk : children M r = K ++ [r+L] := children_split_x hl (mem_children_iff.mpr ⟨by omega,hp⟩)
  have he (i) (hi : i ∈ K) :
      cnt (M.take (r+L)) (valuation (M.take (r+L))) r i = cnt M (valuation M) r i := by
    obtain ⟨hi',he⟩ := List.mem_filter.mp hi
    have ht := of_decide_eq_true he
    refine cnt_eq_of (preserved h hp hi' ht) ((ha i ht).1 (fun hd => ?_))
    exact nodep_sib hl I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h.zero hp (.refl _)
      (by intro hh;omega) _ _ le_rfl hi' ht _ _ (dependency h hp hu hd) (.refl _)
  have ho (t) (ht : t ∈ K.map (cnt M (valuation M) r)) : isOT t = true := by
    rcases cnt_single hc hg r t (by rw [hk,List.map_append];exact List.mem_append_left _ ht)
      with rfl|hh
    · rfl
    exact hh.1
  have hh := (hc' r (by rw [List.length_take];omega)).1
  rw [at_two h hg,hh,oRhs,hv,children_take,List.map_congr_left he,
    sf_psi_spArg (hg.ot_v _ hrM) (isOT_sumN _ ho),sumN_nzs ho]
  rfl

theorem quiet_le (hg : Good3 M (valuation M)) (hp : par M 0 (r+L) = some r)
    (hu : upg M (r+L-1) = none) :
    (valuation (expand M 2)).o r ≤ (valuation M).o r := by
  have he := quiet h hg hp hu
  have I := h.inv
  have hl := h.len
  have hc := consistent h.std.1 h.std.2
  obtain ⟨rk,hr⟩ := rk_std h.std.1 h.std.2
  obtain ⟨B,hb,hB,_⟩ := qr_o_r hl I.r0p I.sibDec h.par h.zero hp hc hg hr
  rw [← hB] at he
  have ho := hg.ot_o r (by omega)
  rw [hb] at ho
  have hlt : B < app B (psi (succ ((valuation M).v r)) z z) := lt_app_of (by simp)
  refine direct h hg hp (partial_step h le_rfl) ?_ ⟨_,he⟩ ?_
  · rw [he];exact psi_ot_prefix ho
  rw [he,hb]
  exact psi_arg_le hlt.le

#print axioms quiet
#print axioms quiet_le
end Local
end Ytosk.Inverse.Pivot
