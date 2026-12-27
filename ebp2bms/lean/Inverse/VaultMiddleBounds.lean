import Inverse.VaultMiddleLimit

/-! # Sandwich when the middle column is counted -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Middle
open Thin.Proved.Ytosk.V3Main.SeedPF
variable {K : List Nat}
variable (h : Case M r L) (hp : par M 0 (r+L) = some q) (hne : q ≠ r)
  (hk : CL M r = K ++ [q]) (I : Thin.Basic M ρ rk) (C : Thin.Context M ρ rk)
include h hp hne hk I C


def Stable (M : Mat) (ρ : Valn) (r L q : Nat) (K : List Nat) : Prop :=
  let B := t2B (ρ.v r) ρ K
  sh (ρ.v r) (qnS M ρ r L q) B = B

theorem relation (hf : Stable M ρ r L q K) :
    V3Main.SeedPF.QNRel M ρ r L q K := by
  have hi := (Local.source h).size
  refine ⟨hf,Thin.Proved.Ytosk.qn_Bc h.std.1 h.std.2 I h.len h.par hp hne hk,fun τ hc => ?_⟩
  obtain ⟨w,he,_,hw,⟨a,b,hab⟩,_,_⟩ := Thin.middle h.std.1 h.std.2 I C h.len h.par hp hne hk hc
  have hv := I.good.ot_v _ hi
  have hu : ρ.v r < add (ρ.v r) w := by rw [hab];exact lt_add_principal _ _ _
  have hh := tqN_facts hv (Thin.Proved.Ytosk.qnS_ot I hi L q) (qnS_gt M ρ r L q) hu (isOT_add hv hw)
  exact ⟨_,he,fun k => ⟨(hh k).2.1,(hh k).2.2⟩⟩

theorem bounds (hf : Stable M ρ r L q K)
    (hn : ∀ n, Good3 (expand M (n+1)) (valuation (expand M (n+1)))) (k : Nat) :
    let X := ρ.o r
    let Y := (valuation (expand M (k+2))).o r
    fsD X (natT k) < Y ∧ Y < X := by
  obtain ⟨hX,hJ⟩ := sInvXJ_std h.std.1 h.std.2
  have hl := h.len
  have hq := par_lt _ _ _ _ hp
  have hr := par_lt _ _ _ _ h.par
  have hi := (Local.source h).size
  obtain ⟨hpq,hb,hcl⟩ := h.indirect hp hne
  have hoq : ρ.o q = psi (ρ.v q) z z := by rw [o_cl_eq I.cons I.good (by omega),hcl];rfl
  have ho := (Thin.last_leaf I hi hk hoq).2.2
  obtain ⟨hc,hrk,_,_⟩ := Thin.erase I (C.drop (by omega)) hl
  have hvr := Thin.Proved.Ytosk.v_take_of_untopped I hl hr
    (Thin.Proved.Ytosk.topP_C h.std.1 h.std.2 I hl h.par hp hne) hc
  obtain ⟨w,he,_,hw,⟨a,b,hab⟩,hle,hvq⟩ := Thin.middle h.std.1 h.std.2 I C hl h.par hp hne hk hc
  have hs := h.standard_step (k+2)
  have hcn := consistent hs.1 hs.2
  have hgn : Good3 (expand M (k+2)) (valuation (expand M (k+2))) := hn (k+1)
  have hL := (h.cut (by omega : 2 ≤ k+2)).size
  have hd := (cl_vals hcn hgn (show r < (expand M (k+2)).length by omega)).2
  have hqo := hgn.ot_o q (by omega)
  have hres := relation h hp hne hk I C hf
  have hv := I.good.ot_v _ hi
  have hu : ρ.v r < add (ρ.v r) w := by rw [hab];exact lt_add_principal _ _ _
  have hh := tqN_facts hv (Thin.Proved.Ytosk.qnS_ot I hi L q) (qnS_gt M ρ r L q) hu (isOT_add hv hw)
  have hlev := qn_omega_lev hX hJ I.cons I.good I.rank (by omega) h.par hp hpq hb
  have hot : isOT (sumN (one :: ((children M q).filter (fun d => decide (d < r+L))).map
      (bumpTerm M ρ q))) = true := by
    apply isOT_sumN
    intro t ht
    simp only [List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨d,_,rfl⟩
    · rfl
    exact isOT_bumpTerm I.good _ _
  dsimp only
  rw [h.gexp (k+2)] at hcn hd hqo ⊢
  refine ⟨(Thin.Proved.Ytosk.ALbB.base_qn h.std.1 h.std.2 I C h.nz h.last_row hl h.par hp hne
    hk hres (h.good_all hn) hcn).1,?_⟩
  have hval := seed_r_value_qnV3 h.std.1 h.std.2 I C h.nz h.last_row hl h.par hp hne hk hres
    hc ⟨_,hrk⟩ hvr he (fun i => (hh i).2) (k+2) (by omega) (fun m hm _ => h.good_all hn m hm)
    _ hcn hqo hd
  rw [hval,ho,hvq]
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,app_lt_app_left _
    (psi_lt_psi_z_iff.mpr (.inl (iteration hv hot hw hlev hu hle _)))⟩)

#print axioms bounds
end Middle
end Ytosk.Inverse.ThirdRow
