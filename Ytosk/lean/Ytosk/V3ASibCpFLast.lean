/-
**`HSibColV3` without `hSC` and `hCopy`, for every route to the last frame (agent Sib, 2026-11-16).**

`V3ASibCpF` removes the cycle with `vra-seed-c` and `vra-copy-esc` for the route through `T2VRACDomT`.  The lemmas
of agent CpF reach `T2VRASeedC` through the last frame (`ACpF.T2VRASeedCLast`), and each route to the last frame is a
statement at one step that takes three facts of the step: `T2BelowAtV3U`, the C1 field of the bundle `SeedPFResV3`,
and `T2VRAPre`.  `LastFrameS` is that form.  The three facts come from the sibling comparison at the step
(`seedPF_at`, `pre_at`), so any route in the form `LastFrameS` gives `HSibColV3` without a cycle.

- `lastFrameS_of_dom` (`ACpF.t2VRASeedCLast_of_dom`), `lastFrameS_of_lit` (`ACpF.t2VRASeedCLast_of_lit`).
- `inv3V3_sib_of_others_last`, `hSibColV3_of_others_last`; `hSibColV3_of_others_lit`.
-/
import Ytosk.V3ASibCpF
import Ytosk.V3ACpFSeedCLit

namespace Ytosk.ASib
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
open Ytosk.ACpF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **A route to the last frame**: `T2VRASeedCLast M ρ` at a step of type `t = 2`, given the three facts of the
step that the chain derives from the sibling comparison. -/
def LastFrameS : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) = 2 →
    T2BelowAtV3U M ρ →
    (∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → CRel M ρ r L q ∧ T2SeedCBig M ρ r L q) →
    T2VRAPre M ρ → T2VRASeedCLast M ρ

theorem lastFrameS_of_dom (hDom : T2AtV3 (fun M ρ => T2VRACDomT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => T2VRASeedCLast2 M ρ)) : LastFrameS :=
  fun M ρ rk C hz h2 hB hC1 hPre =>
    t2VRASeedCLast_of_dom hB C hz h2 hC1 hPre (hDom M ρ rk C hz h2) (hLast2 M ρ rk C hz h2)

theorem lastFrameS_of_lit (hLit : T2AtV3 (fun M ρ => C1Lit M ρ)) (hLev : T2AtV3 (fun M ρ => C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => T2VRASeedCLast2 M ρ)) : LastFrameS :=
  fun M ρ rk C hz h2 hB hC1 _ =>
    t2VRASeedCLast_of_lit hB C hz h2 hC1 (hLit M ρ rk C hz h2) (hLev M ρ rk C hz h2) (hLast2 M ρ rk C hz h2)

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
    (hL : LastFrameS)
    (hE3 : T2AtV3 (fun M _ => T2VRACopyEsc3 M))

include hBXU2 hVF21 hK6 hL in
/-- **`hSC` where the sibling comparison holds**, from a route to the last frame. -/
theorem hSC_S_of_last : T2AtV3S (fun M _ => T2VRASeedC M) := by
  intro M ρ rk C hW hpW hz h2
  have aBXU2 := hBXU2 M ρ rk C hz h2
  have aVF21 := hVF21 M ρ rk C hz h2
  have aK6 := hK6 M ρ rk C hz h2
  exact seedC_at_of_last C hW hpW hz h2 aBXU2 aVF21 aK6
    (hL M ρ rk C hz h2 (t2BelowAtV3U_of C hz h2 aBXU2) (seedPF_at C hW hpW hz h2 aVF21 aK6).C1
      (pre_at C hW hpW hz h2 aBXU2 aVF21 aK6))

include hBXU2 hVF21 hK6 hQNd hVD hAGP hL hE3 in
/-- **`hCopy` where the sibling comparison holds**, from `T2VRACopyEsc3` and a route to the last frame. -/
theorem hCopy_S_of_last : T2AtV3S (fun M _ => T2VRACopyEsc2 M) := by
  intro M ρ rk C hW hpW hz h2
  have I : Inv3W M ρ rk := coreW C.S C.I
  have aBXU2 := hBXU2 M ρ rk C hz h2
  have aVF21 := hVF21 M ρ rk C hz h2
  have aK6 := hK6 M ρ rk C hz h2
  have Kc : C2Kids M ρ := c2Kids_of3 C.std C.ne I hz h2 (c2Kids3_of4 C.std C.ne I hz h2
    (c2Kids4_of5 C.std C.ne I hz h2 (c2Kids5_of6 C.std C.ne I hz h2 aK6)))
  exact copyEsc2_at C hz h2 (t2BelowAtV3U_of C hz h2 aBXU2) (seedPF_at C hW hpW hz h2 aVF21 aK6) Kc
    (pre_at C hW hpW hz h2 aBXU2 aVF21 aK6) (hQNd M ρ rk C hz h2)
    (hSC_S_of_last hBXU2 hVF21 hK6 hL M ρ rk C hW hpW hz h2)
    (hVD M ρ rk C hz h2) (hAGP M ρ rk C hz h2) (hE3 M ρ rk C hz h2)

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hVD hAGP hL hE3 in
/-- **`Inv3V3 ∧ SibColW` at every standard matrix** from the residuals of `translation_order_res30` other than
`hSib3`, `hSC`, `hCopy`, a route to the last frame, and `T2VRACopyEsc3`. -/
theorem inv3V3_sib_of_others_last :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk ∧ SibColW M ρ :=
  inv3V3_sib_of_localS hDI hF hAbsU hSeeds hQR hQN (t2AtV3S_of hBXU2) (t2AtV3S_of hVF21) (t2AtV3S_of hK6)
    (t2AtV3S_of hC2R4) (t2AtV3S_of hFD) (t2AtV3S_of hQNd)
    (hSC_S_of_last hBXU2 hVF21 hK6 hL)
    (hCopy_S_of_last hBXU2 hVF21 hK6 hQNd hVD hAGP hL hE3)
    (t2AtV3S_of hVD) (t2AtV3S_of hAGP)

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hVD hAGP hL hE3 in
/-- **`HSibColV3`** from the residuals of `translation_order_res30` other than `hSib3`, `hSC`, `hCopy`, a route to
the last frame, and `T2VRACopyEsc3`. -/
theorem hSibColV3_of_others_last : HSibColV3 :=
  hSibColV3_of_localS hDI hF hAbsU hSeeds hQR hQN (t2AtV3S_of hBXU2) (t2AtV3S_of hVF21) (t2AtV3S_of hK6)
    (t2AtV3S_of hC2R4) (t2AtV3S_of hFD) (t2AtV3S_of hQNd)
    (hSC_S_of_last hBXU2 hVF21 hK6 hL)
    (hCopy_S_of_last hBXU2 hVF21 hK6 hQNd hVD hAGP hL hE3)
    (t2AtV3S_of hVD) (t2AtV3S_of hAGP)

end

/-- **`HSibColV3`** with the route to the last frame through `C1Lit` and `C1LevT`. -/
theorem hSibColV3_of_others_lit (hDI : HDropInputsV3) (hF : HFrameV3)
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
    (hLit : T2AtV3 (fun M ρ => C1Lit M ρ)) (hLev : T2AtV3 (fun M ρ => C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => T2VRASeedCLast2 M ρ))
    (hE3 : T2AtV3 (fun M _ => T2VRACopyEsc3 M)) : HSibColV3 :=
  hSibColV3_of_others_last hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hVD hAGP
    (lastFrameS_of_lit hLit hLev hLast2) hE3

#print axioms lastFrameS_of_dom
#print axioms lastFrameS_of_lit
#print axioms inv3V3_sib_of_others_last
#print axioms hSibColV3_of_others_last
#print axioms hSibColV3_of_others_lit

end Ytosk.ASib
