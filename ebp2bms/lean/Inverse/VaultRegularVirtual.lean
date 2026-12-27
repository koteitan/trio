import Inverse.VaultRegularPlain

/-! # The virtual valuation needs standardness at a single index -/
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

namespace Virtual
open T Classical Ytosk Ytosk.LB Ytosk.WfQrL1 Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 G ALbU
-- Specialize ALbU.upg_virt to the current iterate in the induction.
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
  (hM : Std M) (hS : M ≠ SRO) (I : Thin.Basic M ρ rk) (Ctx : Thin.Context M ρ rk)
  (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
  {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
  (hq : par M 0 (r + L) = some r) (hux : upg M (r + L - 1) = some (r + L))
include hM hS I Ctx hz h2 hlen hr hq hux

local notation "τ₀" => drop1 M (r + L) rk
local notation "V₀" => ρ.v r
local notation "Cu" => CU M r L
local notation "νm" => nuS (CU M r L) (ρ.v r) ρ (drop1 M (r + L) rk)
local notation "Xo" => t2X1 M r L (drop1 M (r + L) rk)

/-- **The engine with the virtual valuation**: from the sandwich at the base `(o, x − 1)` against
`Ω_{V + m + 1}`, the sandwich at `(o, r)` against `ψ_V(σ^m(X₁))`. -/
theorem atShift (m : Nat) (hOTr : isOT (psi V₀ (shIt V₀ (succ V₀) Xo m) z) = true) {η : T}
    (hBase : RO η (ρ.o (r + L - 1)) (psi (addN V₀ (m + 1)) z z)) :
    RO η (ρ.o r) (psi V₀ (shIt V₀ (succ V₀) Xo m) z) := by
  obtain ⟨hC0, hR0, hG0, ST, hXT, hJT, hxT, he2T, ⟨q', hqT⟩, hnvr, hnvx, hvr⟩ :=
    Thin.Proved.Ytosk.ALbU.upg_T_ctx hM hS I Ctx hz h2 hlen hr hq hux
  obtain ⟨heo, hev, hsp, hq0, hS0⟩ := Thin.Proved.Ytosk.ALbU.virt_eqs hM hS I Ctx hz h2 hlen hr hq hux m
  have hrx : r < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have hrx1 : r ≠ r + L - 1 := rx_of_sv hlen I.z2 I.z1 hr hux
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hVo : isOT V₀ = true := I.good.ot_v r hrM
  have hV'o : isOT (succ V₀) = true := isOT_succ hVo
  have hVV : V₀ < succ V₀ := lt_succ_self _
  have hAx1 : Anc0 M r (r + L - 1) := anc_between hA (r + L - 1) (by omega) (by omega)
  have hDr : DepX (M.take (r + L)) (r + L - 1) true r :=
    dep_anc_x ST.uat ST.z2 ST.r12 ST.bumpE2 hxT he2T (WfTerm.anc0_take hAx1 (by omega))
  have hnCr : ¬ Cu false r := fun h => by have := h.2; omega
  -- the value at `r`
  have hor : oRhs M (νm m) r = psi V₀ (shIt V₀ (succ V₀) Xo m) z := by
    unfold oRhs
    rw [nuS_v_out hnCr m, sf_psi_spArg hVo hS0, hsp]
  -- the base value
  have hx1C : Cu true (r + L - 1) := ⟨DepX.leaf, by omega⟩
  have hτx : (drop1 M (r + L) rk).o (r + L - 1) = psi (succ V₀) z z := by
    have hxT' : r + L - 1 < (M.take (r + L)).length := by omega
    rw [(hC0 _ hxT').1, WfQrL10.oRhs_sub (fun d hd => by rw [children_last hxT] at hd; simp at hd),
      Thin.Proved.Ytosk.V3Main.SeedPF.sv_last_v hM hS I Ctx hlen hr hq hux hC0, sf_ot (WfQrL10.isOT_om hV'o)]
  have hbv : ∀ j, shIt V₀ (succ V₀) (psi (succ V₀) z z) j = psi (addN V₀ (j + 1)) z z := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      show sh V₀ (succ V₀) (shIt V₀ (succ V₀) (psi (succ V₀) z z) j) = _
      rw [ih, sh_psi_gt (lt_addN (by omega)), sh_z, shf_addN hVo (by omega)]
  have hνx : (nuR (νm m) r (oRhs M (νm m) r)).o (r + L - 1) = psi (addN V₀ (m + 1)) z z := by
    rw [nuR_o_ne _ _ (Ne.symm hrx1), nuS_o_in hx1C, hτx, hbv]
  have key := Thin.Proved.Ytosk.ALbU.upg_sub_engine hM hS I Ctx hz h2 hlen hr hq hux
    (ν := nuR (νm m) r (oRhs M (νm m) r)) (η := η)
    (by
      intro i hi hnD
      have hir : i ≠ r := fun h => hnD (Or.inl ⟨h ▸ hDr, by omega, by omega⟩)
      rw [nuR_o_ne _ _ hir]
      exact nuS_o_out (fun h => hnD (Or.inl ⟨h.1, by have := h.2; omega, hi⟩)) m)
    (by
      intro i hi hnD
      exact nuS_v_out (fun h => hnD (Or.inl ⟨h.1, by have := h.2; omega, hi⟩)) m)
    (by rw [hνx]; exact hBase)
    (by intro s _; exact ⟨_, hνx⟩)
    (by
      intro i hE hne
      by_cases hir : i = r
      · rw [hir, nuR_o_r]
        apply oRhs_congr (by rfl)
        intro c hc _ _
        exact (nuR_o_ne _ _ (by have := (mem_children hc).1; omega)).symm
      · have hCi : Cu true i := ⟨hE.1, by have := hE.2.1; omega⟩
        rw [nuR_o_ne _ _ hir, heo i hCi hne]
        apply oRhs_congr (by rfl)
        intro c hc _ _
        exact (nuR_o_ne _ _ (by have := (mem_children hc).1; have := hE.2.1; omega)).symm)
    (by
      intro i hE
      have hir : i ≠ r := fun h => by rw [h] at hE; exact hnvr hE.1
      have hCi : Cu false i := ⟨hE.1, by have := hE.2.1; omega⟩
      show (νm m).v i = vRhs M (nuR (νm m) r (oRhs M (νm m) r)) i
      rw [hev i hCi]
      apply vRhs_congr
      · intro _ _ _; rfl
      · intro _ _ _ _; rfl
      · intro j hj _ _ _ k hk
        exact (nuR_o_ne _ _ (by
          have := (mem_children hj).1; have := (mem_children hk).1; have := hE.2.1; omega)).symm)
    (by
      intro i hE
      by_cases hir : i = r
      · rw [hir, nuR_o_r, hor]; exact ⟨hOTr, _, _, rfl⟩
      · have hCi : Cu true i := ⟨hE.1, by have := hE.2.1; omega⟩
        rw [nuR_o_ne _ _ hir, nuS_o_in hCi]
        have hiT : i < (M.take (r + L)).length := by rw [hlT]; exact hE.2.2
        obtain ⟨hot, hform⟩ := single_o hC0 hG0 hiT
        exact ⟨isOT_shIt hVo hV'o hVV hot m, shIt_single hform m⟩)
    (by
      intro i hE
      have hir : i ≠ r := fun h => by rw [h] at hE; exact hnvr hE.1
      have hCi : Cu false i := ⟨hE.1, by have := hE.2.1; omega⟩
      show isOT ((νm m).v i) = true
      rw [nuS_v_in hCi]
      exact isOT_shfIt hVo hV'o hVV (hG0.ot_v i (by rw [hlT]; exact hE.2.2)) m)
  rwa [nuR_o_r, hor] at key

#print axioms atShift
end Virtual

end Ytosk.Inverse.Regularity

