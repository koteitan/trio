import Inverse.VaultRegularReplay

/-! # Strict loss at the parent of a deleted counted leaf -/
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

theorem strict (hs : standard M) (hl : p+1=M.length) (hg : Good3 M (valuation M))
    (ht : Outputs (M.take p)) (hp : p ∈ CL M i) :
    (valuation (M.take p)).o i < (valuation M).o i := by
  have hs' := Sibling.take (i:=p) hs
  obtain ⟨rk,hr⟩ := rk_std hs'.1 hs'.2
  have H : Truncation.Data M p (valuation M) (valuation (M.take p)) rk :=
    ⟨hl,hs,consistent hs.1 hs.2,hg,consistent hs'.1 hs'.2,hr,
      fun i hi => ht i (by rw [lenT hl];exact hi)⟩
  have hi := (mem_children (cl_mem_children hp)).1
  have hk := split_last_max _ _ (cl_sorted M i) hp
    (fun d hd => by have := (mem_children (cl_mem_children hd)).2;omega)
  have hm : i < M.length := by omega
  have hle := Truncation.before_last H hi hk
  obtain ⟨s,y,he⟩ := o_psi_form H.full (by omega : p < M.length)
  have ho := hg.ot_o _ (by omega : p < M.length)
  rw [he] at ho
  rw [o_cl_eq H.pre (Truncation.good H) (by rw [lenT hl];omega : i < (M.take p).length),
    o_last_form H.full hm (hg.ot_v _ hm) hk (fun d hd =>
      single_o H.full hg (mem_children (cl_mem_children hd)).2) (cl_vals H.full hg hm).2 he]
  apply psi_lt_psi_z_iff.mpr
  rcases (Truncation.monotone H hi).2.eq_or_lt with hv|hv
  · exact .inr ⟨hv,hle.trans_lt (lt_step ho z)⟩
  exact .inl hv

theorem cutRow (H : Horizontal.Case M r L) (ht : Outputs (M.take (r+L))) :
    (valuation (M.take (r+L))).o r < (valuation M).o r := by
  apply strict H.std H.len H.good ht
  have hm : r+L ∈ children M r := mem_children_iff.mpr ⟨by have := H.len;omega,H.par⟩
  refine List.mem_filter.mpr ⟨hm,decide_eq_true (show Counted M r (r+L) from ⟨?_,?_⟩)⟩
  · intro he
    have h₂ : entry M 2 (r+L) = 1 := e2_of_col he
    rw [H.e2] at h₂;contradiction
  rw [isUpg_x0 H.len H.pos H.par H.e2];simp

#print axioms strict

end Ytosk.Inverse.Regularity

