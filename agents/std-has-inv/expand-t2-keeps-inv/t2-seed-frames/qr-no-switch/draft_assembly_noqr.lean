/-
**Assembly sketch for the orchestrator (agent QS, 2026-11-15). Not part of the build.**

The two gateway statements — order preservation and "every standard matrix has `Inv3V3`" — from the hypotheses of
`translation_order_res30` with
  `hVF21`  replaced by  `hVF21Q : T2AtV3 (fun M ρ => SeedVFResV3R21Q M ρ)`   (no `pf.qr`, i.e. no `QRNoSwitchD`),
  `hK6`    replaced by  `hK7 : T2AtV3 (fun M ρ => C2Kids7 M ρ)`               (field 2 of `C2Kids6` alone).
`order_noqr` goes through `translation_order_res10` (the level of `SeedVFResV3R5`); `inv3V3_noqr` goes through
`inv3V3_all`, because the theorems `inv3V3_res…res29` of `V3InvRes.lean` are private.
Check: LEANMAN_TIMEOUT=900 leanman check --backend lean -C <repo>/Ytosk/lean <this file>
(the modules `Ytosk.V3AQSQRFree` and `Ytosk.V3AQSC2KidsF1` have to be built first).
-/
import Ytosk.V3AQSQRFree
import Ytosk.V3AQSC2KidsF1
import Ytosk.V3InvRes

namespace Ytosk.AQS
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21Q : T2AtV3 (fun M ρ => SeedVFResV3R21Q M ρ))
    (hK7 : T2AtV3 (fun M ρ => C2Kids7 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21Q hK7 hC2R4 hFD hQNd hSC hCopy hVD hAGP

/-- Order preservation below SRO without `QRNoSwitchD` and without field 1 of `C2Kids6`. -/
theorem order_noqr
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res10 hDI hF hAbsU hSeeds hQR hQN hBXU2
    (hCanonHard2_of_3 (hCanonHard3_of_sibCol (hSibColV2_of_3 hSib3)))
    (hVF5_of_Q hSib3 hBXU2 hQNd hSC hVF21Q)
    (fun M ρ rk C hz h2 => c2Kids5_of6 C.std C.ne (coreW C.S C.I) hz h2 (hK6_of_K7 hK7 M ρ rk C hz h2))
    hC2R4 hFD hQNd hSC hCopy hVD
    (fun M ρ rk C hz h2 => t2VRAK_KAG2_of_P (hAGP M ρ rk C hz h2)) hA hB hAS hBE hlt

/-- Every standard matrix (`≠ SRO`, `≠ []`) has `Inv3V3`, without `QRNoSwitchD` and without field 1 of `C2Kids6`. -/
theorem inv3V3_noqr : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk := by
  have hCanH2 : HCanonHard2 := hCanonHard2_of_3 (hCanonHard3_of_sibCol (hSibColV2_of_3 hSib3))
  have hCan : HCanon := hCanon_of_hard (hCanonHard_of_2 hCanH2)
  have hBXU : T2AtV3 T2BelowAtV3U := fun M ρ rk C hz h2 => t2BelowAtV3U_of C hz h2 (hBXU2 M ρ rk C hz h2)
  have hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ) := fun M ρ rk C hz h2 =>
    c2Kids5_of6 C.std C.ne (coreW C.S C.I) hz h2 (hK6_of_K7 hK7 M ρ rk C hz h2)
  have hK4 : T2AtV3 (fun M ρ => C2Kids4 M ρ) := fun M ρ rk C hz h2 =>
    c2Kids4_of5 C.std C.ne (coreW C.S C.I) hz h2 (hK5 M ρ rk C hz h2)
  have hK3 : T2AtV3 (fun M ρ => C2Kids3 M ρ) := fun M ρ rk C hz h2 =>
    c2Kids3_of4 C.std C.ne (coreW C.S C.I) hz h2 (hK4 M ρ rk C hz h2)
  have hK : T2AtV3 (fun M ρ => C2Kids M ρ) := fun M ρ rk C hz h2 =>
    c2Kids_of3 C.std C.ne (coreW C.S C.I) hz h2 (hK3 M ρ rk C hz h2)
  have hC2R3 := fun M ρ rk (C : StepCtx3 M ρ rk) hz h2 r L q k hlen hr hq hqr hncl hu => t2C2RootRel3_of4
      (hK4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu) (hC2R4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)
  have hC2R := fun M ρ rk (C : StepCtx3 M ρ rk) hz h2 r L q k hlen hr hq hqr hncl hu =>
    t2C2RootRel_of3 C.std C.ne (coreW C.S C.I) hz h2
      hlen hr hq hqr hncl (hC2R3 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)
  have hVF5 := hVF5_of_Q hSib3 hBXU2 hQNd hSC hVF21Q
  have hVF4 : T2AtV3 (fun M ρ => SeedVFResV3R4 M ρ) := fun M ρ rk C hz h2 =>
    seedVFResV3R4_of C.std C.ne (coreW C.S C.I) (hVF5 M ρ rk C hz h2)
  have hVF3 : T2AtV3 (fun M ρ => SeedVFResV3R3 M ρ) := fun M ρ rk C hz h2 =>
    seedVFResV3R3_of C.std C.ne (coreW C.S C.I) C (hVF4 M ρ rk C hz h2)
  have hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M) := fun M ρ rk C hz h2 => t2VRAK_KAG2_of_P (hAGP M ρ rk C hz h2)
  exact inv3V3_all (hDropV3_of_inputs hDI) hF (expOutV3_of_core hF (expCore0_of_seedsU hAbsU hSeeds))
    (expOut1_of_step_inputs hF hQR hQN)
    (expOut2_of_inputsU hF hBXU (SeedFO.hFO_of_C2rel hC2R)
      (hSF_of4 hCan (fun M ρ rk C hz h2 => (hVF3 M ρ rk C hz h2).pf) hK hC2R)
      (hSP_of4 hCan (fun M ρ rk C hz h2 => (hVF3 M ρ rk C hz h2).pf) hK hC2R)
      (hN_of8 hCan hBXU hVF3 hFD hK hQNd hSC hCopy hVD hAG))

end

#print axioms order_noqr
#print axioms inv3V3_noqr

end Ytosk.AQS
