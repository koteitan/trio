import Inverse.VaultRegularMiddleOrder

/-! # Recover the upper bound using only shorter expansions -/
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

theorem middleBound (good : Terms) (hf : Middle.Stable M (valuation M) r L q K)
    (prev : ∀ m, 1 ≤ m → m < k+2 → Good3 (expand M m) (valuation (expand M m))) :
    AtCentre M r (k+2) := by
  obtain ⟨hX,hJ⟩ := sInvXJ_std h.std.1 h.std.2
  have hl := h.len
  have hq := par_lt _ _ _ _ hp
  have hr := par_lt _ _ _ _ h.par
  have hi := (Local.source h).size
  obtain ⟨hpq,hb,hcl⟩ := h.indirect hp hne
  have hoq : (valuation M).o q = psi ((valuation M).v q) z z := by rw [o_cl_eq I.cons I.good (by omega),hcl];rfl
  have ho := (Thin.last_leaf I hi hk hoq).2.2
  obtain ⟨hc,hrk,_,_⟩ := Thin.erase I (C.drop (by omega)) hl
  have hvr := Thin.Proved.Ytosk.v_take_of_untopped I hl hr
    (Thin.Proved.Ytosk.topP_C h.std.1 h.std.2 I hl h.par hp hne) hc
  obtain ⟨w,he,_,hw,⟨a,b,hab⟩,hle,hvq⟩ := Thin.middle h.std.1 h.std.2 I C hl h.par hp hne hk hc
  have hs := h.standard_step (k+2)
  have hcn := consistent hs.1 hs.2
  have hL := (h.cut (by omega : 2 ≤ k+2)).size
  have hd := middleDec h hp hne hk I C (prev (k+1) (by omega) (by omega))
  refine ⟨hd,?_⟩
  rw [Dec,cvals_eq_mapC hcn] at hd
  have hqo := (good _ hs).ot_o q (by omega)
  have hres := Middle.relation h hp hne hk I C hf
  have hv := I.good.ot_v _ hi
  have hu : (valuation M).v r < add ((valuation M).v r) w := by rw [hab];exact lt_add_principal _ _ _
  have hh := tqN_facts hv (Thin.Proved.Ytosk.qnS_ot I hi L q) (qnS_gt M (valuation M) r L q) hu (isOT_add hv hw)
  have hlev := qn_omega_lev hX hJ I.cons I.good I.rank (by omega) h.par hp hpq hb
  have hot : isOT (sumN (one :: ((children M q).filter (fun d => decide (d < r+L))).map
      (bumpTerm M (valuation M) q))) = true := by
    apply isOT_sumN
    intro t ht
    simp only [List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨d,_,rfl⟩
    · rfl
    exact isOT_bumpTerm I.good _ _
  rw [h.gexp (k+2)] at hcn hd hqo ⊢
  have hval := seed_r_value_qnV3 h.std.1 h.std.2 I C h.nz h.last_row hl h.par hp hne hk hres
    hc ⟨_,hrk⟩ hvr he (fun i => (hh i).2) (k+2) (by omega) (by
      intro m hm hm' τ ht
      rw [← h.gexp] at ht ⊢
      have hs' := h.standard_step m
      obtain ⟨_,R⟩ := rk_std hs'.1 hs'.2
      exact good3_congr (prev m hm hm') (agree_of_cons (consistent hs'.1 hs'.2) ht R))
    _ hcn hqo hd
  rw [hval,ho,hvq]
  apply le_of_lt
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,app_lt_app_left _
    (psi_lt_psi_z_iff.mpr (.inl (Middle.iteration hv hot hw hlev hu hle _)))⟩)


#print axioms middleBound

end Ytosk.Inverse.Regularity

