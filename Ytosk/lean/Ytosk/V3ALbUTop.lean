/-
**t = 2, class upg: `HCntRoot2` on the class from the order residuals alone (2026-11-15, agent LbU).**

- `upgARes_holds` : `UpgARes M ρ` when the expansions `M[m]` (`m ≥ 1`) have `Good3`. The standard form of
  `ψ_V(σ^m(X₁))` is that of the value of `r` in `M[m + 1]` (`seed_r_value_svV3`); then `upgARes_of_ot` (V3ALbUVirt).
- `upgARes_all` : the residual `UpgARes` for every standard matrix of type 2, from `Inv3V3` of every standard matrix.
- `hCntRoot2Upg_holds` : `HCntRoot2Upg` from `HDropV3`, `HFrameV3`, `T2BelowAtV3U2` and `Inv3V3` of every standard
  matrix. No hypothesis outside the order residuals is left for the class upg.
-/
import Ytosk.V3ALbUVirt
import Ytosk.V3ALbUMain

namespace Ytosk.ALbU
open T Classical Ytosk Ytosk.LB Ytosk.WfQrL1 Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **`UpgARes` holds** when the expansions `M[m]`, `m ≥ 1`, have `Good3`. -/
theorem upgARes_holds {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hGood : ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ∀ m, 1 ≤ m →
      ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) m) τ →
        Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) m) τ) :
    UpgARes M ρ := by
  intro r L hlen hr hq hux τ hτ X hoX
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  obtain ⟨hC0, hR0, hG0, ST, hXT, hJT, hxT, he2T, ⟨q', hqT⟩, hnvr, hnvx, hvr⟩ :=
    upg_T_ctx hM hS I Ctx hz h2 hlen hr hq hux
  have hrx : r < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hlen2 : 2 ≤ M.length := by omega
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hrT : r < (M.take (r + L)).length := by omega
  have hSt := t2SVStrict_holds hM hS I Ctx hlen hr hq hux
  have hRes : SVRel M ρ r L := ⟨sv_rw_ofV3 hM hS I Ctx hlen hr hq hux hSt⟩
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  have hexp : ∀ m, expand M m = TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m := by
    intro m
    have h := expand_eq_gexp M m hlen2 hzT (by rw [h2, show M.length - 1 = r + L by omega]; exact hr)
    rw [h2, show M.length - 1 = r + L by omega] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  have hOTr : ∀ m, isOT (psi (ρ.v r) (shIt (ρ.v r) (succ (ρ.v r))
      (t2X1 M r L (drop1 M (r + L) rk)) m) z) = true := by
    intro m
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · rw [hm0]
      show isOT (psi (ρ.v r) (t2X1 M r L (drop1 M (r + L) rk)) z) = true
      have := hG0.ot_o r hrT
      rw [o_cl_eq hC0 hG0 hrT] at this
      unfold t2X1
      rw [hvr] at this ⊢
      exact this
    · obtain ⟨rkN, hRN⟩ := rk_expand_t2 hX hJ hz h2 I.rank (m + 1) (by omega)
      rw [hexp (m + 1)] at hRN
      have hCN := cons_of_rk hRN
      have hGN := hGood r L hlen hr (m + 1) (by omega) _ hCN
      have hlN := TRIO.gexp_length (M := M) (j0 := r) (Lb := L) (d0 := entry M 0 (r + L) - entry M 0 r)
        (d1 := entry M 1 (r + L) - entry M 1 r) (n := m + 1) hlen
      have hrN : r < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
          (entry M 1 (r + L) - entry M 1 r) (m + 1)).length := by
        have : 0 < (m + 1) * L := Nat.mul_pos (by omega) (by omega)
        omega
      have hdecN := hGN.dec r hrN
      rw [cvals_eq_mapC hCN] at hdecN
      have hσ := seed_r_value_svV3 hM hS I Ctx hz h2 hlen hr hq hux hRes hC0 hR0 (m + 1) (by omega)
        (fun j h1 _ τ' hτ' => hGood r L hlen hr j h1 τ' hτ') _ hCN hdecN
      rw [show m + 1 - 1 = m by omega] at hσ
      rw [← hσ]; exact hGN.ot_o r hrN
  -- every valuation of `M.take x` gives the same `X₁`
  have hag := agree_of_cons hC0 hτ hR0
  have hXeq : t2X1 M r L τ = t2X1 M r L (drop1 M (r + L) rk) := by
    unfold t2X1
    rw [← (hag r hrT).2]
    congr 2
    apply List.map_congr_left
    intro d hd
    exact ((hag d (mem_children (cl_mem_children hd)).2).1).symm
  rw [hXeq]
  exact upgARes_of_ot hM hS I Ctx hz h2 hlen hr hq hux hOTr hoX

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 in
/-- **The residual `UpgARes` for every standard matrix of type 2**, from `Inv3V3` of every standard matrix. -/
theorem upgARes_all (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk) :
    T2AtV3 (fun M ρ => UpgARes M ρ) := by
  have hG : HGood3 := fun M ρ rk hM hS hne hC hR => by
    obtain ⟨σ, rkS, I⟩ := hInv M hM hS hne
    exact good3_congr I.good (agree_of_cons I.cons hC I.rank)
  intro M ρ rk C hz h2
  have I := coreW C.S C.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std C.std C.ne
  apply upgARes_holds C.std C.ne I C hz h2
  intro r L hlen hr m hm τ hτ
  have hrx : r < r + L := par_lt M 2 _ r hr
  have hlen2 : 2 ≤ M.length := by omega
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  have hexp : expand M m = TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m := by
    have h := expand_eq_gexp M m hlen2 hzT (by rw [h2, show M.length - 1 = r + L by omega]; exact hr)
    rw [h2, show M.length - 1 = r + L by omega] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  obtain ⟨rk', hR'⟩ := rk_expand_t2 hX hJ hz h2 I.rank m hm
  rw [hexp] at hR'
  have hNs : Std (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) := by rw [← hexp]; exact Std.exp _ C.std
  have hNne : TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m ≠ [] := by
    intro h
    have hl := TRIO.gexp_length (M := M) (j0 := r) (Lb := L) (d0 := entry M 0 (r + L) - entry M 0 r)
      (d1 := entry M 1 (r + L) - entry M 1 r) (n := m) hlen
    rw [h] at hl
    have : L ≤ m * L := Nat.le_mul_of_pos_left L (by omega)
    simp at hl; omega
  exact hG _ τ rk' hNs (ne_SRO_of_rk hR') hNne hτ hR'

/-- **`HCntRoot2` on the class upg** from the order residuals `HDropV3`, `HFrameV3`, `T2BelowAtV3U2` and
`Inv3V3` of every standard matrix. -/
theorem hCntRoot2Upg_holds (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk) : HCntRoot2Upg :=
  hCntRoot2Upg_of hDV hF hBXU2 (upgARes_all hInv) hInv

end Ytosk.ALbU

#print axioms Ytosk.ALbU.upgARes_holds
#print axioms Ytosk.ALbU.upgARes_all
#print axioms Ytosk.ALbU.hCntRoot2Upg_holds
