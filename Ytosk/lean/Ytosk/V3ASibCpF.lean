/-
**`HSibColV3` without `hSC` and `hCopy`: the cycle with `vra-seed-c` and `vra-copy-esc` removed
(agent Sib, 2026-11-16).**

`ACpF.hSC_res` and `ACpF.hCopy_res2` reduce the residuals `hSC` (`T2VRASeedC`) and `hCopy` (`T2VRACopyEsc2`) of
`translation_order_res30` to `T2VRACDomT`, `T2VRASeedCLast2`, `T2VRACopyEsc3`, and take the global `HSibColV3`.
`hSibColV3_of_others` takes `hSC` and `hCopy`.  The two cannot be composed.  The lemmas of agent CpF are stated at
one step (`ACpF.t2VRASeedC_of_last`, `ACpF.t2VRASeedCLast_of_dom`), and they read the sibling comparison only
through the bundle `SeedPFResV3` of the step; with `seedPF_at` this bundle comes from the sibling comparison at the
step.  So `hSC` and `hCopy` hold in the form `T2AtV3S` from the three narrower residuals, and `hSibColV3_of_localS`
gives `HSibColV3` from the other 14 residuals of `translation_order_res30` and the three.

- `pre_at`, `seedC_at_of_last`, `seedC_at_of_dom`, `copyEsc2_at`: at one step (`copyEsc2_at` is the proof of
  `ACpF.hCopy_of_esc3` with the facts at the step as hypotheses; the copy was made by a script).
- `inv3V3_sib_of_others_CpF`, `hSibColV3_of_others_CpF`.
-/
import Ytosk.V3ASibAtPF
import Ytosk.V3ACpFChain

namespace Ytosk.ASib
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
open Ytosk.ACpF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **`T2VRAPre` at one step**, from the sibling comparison of `M` and of its proper prefixes. -/
theorem pre_at {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hW : SibColW M ρ) (hpW : ∀ j, 1 ≤ j → j < M.length → SibColW (M.take j) (drop1 M j rk))
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (aBXU2 : T2BelowAtV3U2 M ρ) (aVF21 : SeedVFResV3R21 M ρ) (aK6 : C2Kids6 M ρ) : T2VRAPre M ρ := by
  have I : Inv3W M ρ rk := coreW C.S C.I
  have PF := seedPF_at C hW hpW hz h2 aVF21 aK6
  have BXU : T2BelowAtV3U M ρ := t2BelowAtV3U_of C hz h2 aBXU2
  have Kc : C2Kids M ρ := c2Kids_of3 C.std C.ne I hz h2 (c2Kids3_of4 C.std C.ne I hz h2
    (c2Kids4_of5 C.std C.ne I hz h2 (c2Kids5_of6 C.std C.ne I hz h2 aK6)))
  exact t2VRAPre_ofC BXU C.std C.ne I C hz h2 (t2SeedPreShapeC_ofV3U BXU C.std C.ne I C hz h2 PF.C1 Kc)

/-- **`T2VRASeedC` at one step** from the last frame (`ACpF.T2VRASeedCLast`) at the step. -/
theorem seedC_at_of_last {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hW : SibColW M ρ) (hpW : ∀ j, 1 ≤ j → j < M.length → SibColW (M.take j) (drop1 M j rk))
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (aBXU2 : T2BelowAtV3U2 M ρ) (aVF21 : SeedVFResV3R21 M ρ) (aK6 : C2Kids6 M ρ)
    (aLast : T2VRASeedCLast M ρ) : T2VRASeedC M := by
  have I : Inv3W M ρ rk := coreW C.S C.I
  have PF := seedPF_at C hW hpW hz h2 aVF21 aK6
  have BXU : T2BelowAtV3U M ρ := t2BelowAtV3U_of C hz h2 aBXU2
  have Kc : C2Kids M ρ := c2Kids_of3 C.std C.ne I hz h2 (c2Kids3_of4 C.std C.ne I hz h2
    (c2Kids4_of5 C.std C.ne I hz h2 (c2Kids5_of6 C.std C.ne I hz h2 aK6)))
  exact t2VRASeedC_of_last BXU C hz h2 PF.C1 Kc (pre_at C hW hpW hz h2 aBXU2 aVF21 aK6) aLast

/-- **`T2VRASeedC` at one step** from `T2VRACDomT` and `T2VRASeedCLast2` at the step. -/
theorem seedC_at_of_dom {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hW : SibColW M ρ) (hpW : ∀ j, 1 ≤ j → j < M.length → SibColW (M.take j) (drop1 M j rk))
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (aBXU2 : T2BelowAtV3U2 M ρ) (aVF21 : SeedVFResV3R21 M ρ) (aK6 : C2Kids6 M ρ)
    (aDom : T2VRACDomT M ρ) (aLast2 : T2VRASeedCLast2 M ρ) : T2VRASeedC M := by
  have PF := seedPF_at C hW hpW hz h2 aVF21 aK6
  have BXU : T2BelowAtV3U M ρ := t2BelowAtV3U_of C hz h2 aBXU2
  exact seedC_at_of_last C hW hpW hz h2 aBXU2 aVF21 aK6
    (t2VRASeedCLast_of_dom BXU C hz h2 PF.C1 (pre_at C hW hpW hz h2 aBXU2 aVF21 aK6) aDom aLast2)

/-- **`T2VRACopyEsc2` at one step** (the proof of `ACpF.hCopy_of_esc3`). -/
theorem copyEsc2_at {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (aBXU : T2BelowAtV3U M ρ) (aPF : SeedPFResV3 M ρ)
    (aK : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k →
      T2C2Kids M ρ r L q)
    (aPre : T2VRAPre M ρ)
    (aQN : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc)
    (aC : T2VRASeedC M)
    (aVD : T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M) (aAGP : T2VRAK KAG2P M)
    (aE3 : T2VRACopyEsc3 M) : T2VRACopyEsc2 M := by
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hl : 2 ≤ M.length := len2_of_t2 C hz h2
  have D := C.drop hl
  have I1 := C.pre (M.length - 1) (by omega) (by omega)
  have hag : ∀ τ, Cons (M.take (M.length - 1)) τ →
      Agree (M.take (M.length - 1)) (drop1 M (M.length - 1) rk) τ :=
    fun τ hτ => agree_of_cons I1.cons hτ I1.rank
  have hPre : T2VRAPre M ρ := aPre
  have hSeed : T2VRASeed M :=
    t2VRASeed_ofV3 aBXU C.std C.ne I C hz h2 C.I.vra aPF
      hPre aQN aC
      (fun r L q k hlen hr hq hqr hcl hu =>
        t2C2QKids_of_kids C.std C.ne I hz h2 hlen hr hq hqr (aK r L q k hlen hr hq hqr hcl hu))
  have hVRA := vsmallRAll_expand_t2V3U3 qVRAshK_KVRA3 aBXU C.std C.ne I D hz h2 C.I.vra
    (fun τ hτ => vsmallRAll_congr (hag τ hτ) I1.vra) hSeed hPre aE3
    (t2VRAK_KVRA3_of aVD (t2VRAK_KAG2_of_P aAGP))
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  apply t2VRACopyEsc2_of_vra
  intro r L hlen hr n hn σ hCN
  have hx : M.length - 1 = r + L := by omega
  have hexp : ∀ m, expand M m = G2 M r L m := by
    intro m
    have h := expand_eq_gexp M m hl hzT (by rw [h2, hx]; exact hr)
    rw [h2, hx] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  rw [← hexp n] at hCN ⊢
  exact hVRA n (by omega) σ hCN

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : Ytosk.V3Main.HQRInputsStepV3) (hQN : Ytosk.V3Main.HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))
    (hDom : T2AtV3 (fun M ρ => T2VRACDomT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => T2VRASeedCLast2 M ρ))
    (hE3 : T2AtV3 (fun M _ => T2VRACopyEsc3 M))

include hBXU2 hVF21 hK6 hDom hLast2 in
/-- **`hSC` where the sibling comparison holds**, from `T2VRACDomT` and `T2VRASeedCLast2`. -/
theorem hSC_S : T2AtV3S (fun M _ => T2VRASeedC M) :=
  fun M ρ rk C hW hpW hz h2 => seedC_at_of_dom C hW hpW hz h2 (hBXU2 M ρ rk C hz h2) (hVF21 M ρ rk C hz h2)
    (hK6 M ρ rk C hz h2) (hDom M ρ rk C hz h2) (hLast2 M ρ rk C hz h2)

include hBXU2 hVF21 hK6 hQNd hVD hAGP hDom hLast2 hE3 in
/-- **`hCopy` where the sibling comparison holds**, from `T2VRACopyEsc3` and the residuals of `hSC`. -/
theorem hCopy_S : T2AtV3S (fun M _ => T2VRACopyEsc2 M) := by
  intro M ρ rk C hW hpW hz h2
  have I : Inv3W M ρ rk := coreW C.S C.I
  have aBXU2 := hBXU2 M ρ rk C hz h2
  have aVF21 := hVF21 M ρ rk C hz h2
  have aK6 := hK6 M ρ rk C hz h2
  have Kc : C2Kids M ρ := c2Kids_of3 C.std C.ne I hz h2 (c2Kids3_of4 C.std C.ne I hz h2
    (c2Kids4_of5 C.std C.ne I hz h2 (c2Kids5_of6 C.std C.ne I hz h2 aK6)))
  exact copyEsc2_at C hz h2 (t2BelowAtV3U_of C hz h2 aBXU2) (seedPF_at C hW hpW hz h2 aVF21 aK6) Kc
    (pre_at C hW hpW hz h2 aBXU2 aVF21 aK6) (hQNd M ρ rk C hz h2)
    (seedC_at_of_dom C hW hpW hz h2 aBXU2 aVF21 aK6 (hDom M ρ rk C hz h2) (hLast2 M ρ rk C hz h2))
    (hVD M ρ rk C hz h2) (hAGP M ρ rk C hz h2) (hE3 M ρ rk C hz h2)

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hVD hAGP hDom hLast2 hE3 in
/-- **`Inv3V3 ∧ SibColW` at every standard matrix** from the residuals of `translation_order_res30` other than
`hSib3`, `hSC`, `hCopy`, and the narrower residuals `T2VRACDomT`, `T2VRASeedCLast2`, `T2VRACopyEsc3`. -/
theorem inv3V3_sib_of_others_CpF :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk ∧ SibColW M ρ :=
  inv3V3_sib_of_localS hDI hF hAbsU hSeeds hQR hQN (t2AtV3S_of hBXU2) (t2AtV3S_of hVF21) (t2AtV3S_of hK6)
    (t2AtV3S_of hC2R4) (t2AtV3S_of hFD) (t2AtV3S_of hQNd)
    (hSC_S hBXU2 hVF21 hK6 hDom hLast2)
    (hCopy_S hBXU2 hVF21 hK6 hQNd hVD hAGP hDom hLast2 hE3)
    (t2AtV3S_of hVD) (t2AtV3S_of hAGP)

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hVD hAGP hDom hLast2 hE3 in
/-- **`HSibColV3`** from the residuals of `translation_order_res30` other than `hSib3`, `hSC`, `hCopy`, and the
narrower residuals `T2VRACDomT`, `T2VRASeedCLast2`, `T2VRACopyEsc3`. -/
theorem hSibColV3_of_others_CpF : HSibColV3 :=
  hSibColV3_of_localS hDI hF hAbsU hSeeds hQR hQN (t2AtV3S_of hBXU2) (t2AtV3S_of hVF21) (t2AtV3S_of hK6)
    (t2AtV3S_of hC2R4) (t2AtV3S_of hFD) (t2AtV3S_of hQNd)
    (hSC_S hBXU2 hVF21 hK6 hDom hLast2)
    (hCopy_S hBXU2 hVF21 hK6 hQNd hVD hAGP hDom hLast2 hE3)
    (t2AtV3S_of hVD) (t2AtV3S_of hAGP)

end

#print axioms pre_at
#print axioms seedC_at_of_last
#print axioms seedC_at_of_dom
#print axioms copyEsc2_at
#print axioms inv3V3_sib_of_others_CpF
#print axioms hSibColV3_of_others_CpF

end Ytosk.ASib
