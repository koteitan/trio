import Inverse.VaultSeedTarget

/-! # The shift fixes the unexpanded argument, including an uncounted upgrade -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
variable (h : Case M r L) (hp : par M 0 (r+L) = some q) (hne : q ≠ r)
  (hg : Good3 M (valuation M)) (hn : 2 ≤ n)
include h hp hne



open Extension.Walk
include hg in
theorem fixes (ht : Twins M (valuation M)) (hnc : ¬ Counted M r q) :
    sh ((valuation M).v r) (qnS M (valuation M) r L q) (input M r) = input M r := by
  let ρ := valuation M
  let V := ρ.v r
  let S := qnS M ρ r L q
  obtain ⟨X,J⟩ := sInvXJ_std h.std.1 h.std.2
  obtain ⟨rk,R⟩ := rk_std h.std.1 h.std.2
  have I := Thin.basic h.std hg R
  have hc := consistent h.std.1 h.std.2
  obtain ⟨hq,h₁,h₂,hr⟩ := rows h hp hne
  obtain ⟨hqr,hb,_⟩ := h.indirect hp hne
  have hm := (mem_children hq).2
  have hv := hg.ot_v _ (Local.source h).size
  have hs : isOT S = true := Thin.Proved.Ytosk.qnS_ot I (Local.source h).size L q
  have hvs : V < S := qnS_gt ..
  have hl := Thin.Proved.Ytosk.qn_vqlt h.std.1 h.std.2 I h.len h.par hp hne
  have hd (d) (hd : d ∈ children M r) (hl' : d < q) : S < ρ.v d :=
    hl.trans_le (twins_le X ht hd hq hl' h₁ h₂)
  have hux : shf V S (ρ.v q) = ρ.v q := by
    obtain ⟨ho,he⟩ := value_q h hp hne hg
    unfold ρ
    rw [he]
    exact fixed hv ho (qn_omega_lev X J hc hg R (by have := h.len;omega) h.par hp hqr hb)
  have hlt (d) (hd : d ∈ CL M r) : d < q :=
    lt_of_le_of_ne (Gate.last_child h hp hne d (cl_mem_children hd)) (by
      intro he;rw [he] at hd; exact hnc (of_decide_eq_true (List.mem_filter.mp hd).2))
  have hh : ∀ t ∈ (CL M r).map ρ.o, Single t := (cl_vals hc hg (Local.source h).size).1
  have hl' (t) (ht : t ∈ (CL M r).map ρ.o) := (hh t ht).1
  have hfix : sh V S (sumN ((CL M r).map ρ.o)) = sumN ((CL M r).map ρ.o) := by
    rw [sh_sumN hv hs hvs hl',List.map_map]
    congr 1
    apply List.map_congr_left
    intro d hdm
    exact tg_child_fix X J hc hg R hqr hm h₂ h₁ hr hs hvs
      (fun _ _ h => add_omega_absorb h) (fun d h j _ => hd d h j)
      (fun _ _ _ => hux) (cl_mem_children hdm) (hlt d hdm)
  have hlev : ∀ t ∈ summands (sumN ((CL M r).map ρ.o)), S < lev t := by
    intro t ht
    obtain ⟨d,hm,rfl⟩ := List.mem_map.mp (summands_sumN_sub hh t ht)
    have hi := (mem_children (cl_mem_children hm)).2
    obtain ⟨y,hy⟩ := o_psi_sub hc hi
    unfold ρ
    rw [hy,lev_psi,sf_ot (hg.ot_v _ hi)]
    exact hd d (cl_mem_children hm) (hlt d hm)
  have he := sh_spArg hv hs hvs hv le_rfl (b:=z) rfl (isOT_sumN _ hl')
    (.inr (fun t ht => (hvs.trans (hlev t ht)).ne'))
  rw [shf_self,sh_z,hfix] at he
  exact he.symm.trans (spArg_level fun t ht => ⟨hlev t ht,hvs.trans (hlev t ht)⟩)

#print axioms fixes

end Indirect
end Ytosk.Inverse.ThirdRow

