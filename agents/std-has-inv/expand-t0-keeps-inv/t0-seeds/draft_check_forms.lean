/-
Check of the forms only (2026-11-16, agents/…/t0-seeds): `hT0_of_R2`, `hT0_of_R3` and `hT0_of_comp` give both
hypotheses `hSeeds` and `hAbsU` of `translation_order_res30` in exactly their types. The residuals below (three for
`hT0_of_R2` and `hT0_of_R3`, five for `hT0_of_comp`) replace them
(with `hDI`, which is a hypothesis of `translation_order_res30` already). This file is a draft: it is not part of
the build and it defines no theorem.
-/
import Ytosk.V3AT0S3Comp
import Ytosk.V3KAG2Prefix

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2

example (hDI : HDropInputsV3) (hF : HFrameV3)
    (h2 : T0AtV3 (fun M ρ r L => T0SeedS2R2 M ρ r L)) (h3 : T0AtV3 (fun M ρ r L => T0SeedS3R2 M ρ r L))
    (hw : T0AtV3 (fun M ρ r L => T0AbsWeakRes2 M ρ r L))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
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
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res30 hDI hF (hT0_of_R2 hDI h2 h3 hw).2 (hT0_of_R2 hDI h2 h3 hw).1 hQR hQN hBXU2 hSib3 hVF21 hK6
    hC2R4 hFD hQNd hSC hCopy hVD hAGP hA hB hAS hBE hlt

example (hDI : HDropInputsV3) (hF : HFrameV3)
    (h2 : T0AtV3 (fun M ρ r L => T0SeedS2R2 M ρ r L)) (h3 : T0AtV3 (fun M ρ r L => T0SeedS3R2 M ρ r L))
    (hw : T0AtV3 (fun M ρ r L => T0AbsWeakRes3 M ρ r L))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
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
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res30 hDI hF (hT0_of_R3 hDI h2 h3 hw).2 (hT0_of_R3 hDI h2 h3 hw).1 hQR hQN hBXU2 hSib3 hVF21 hK6
    hC2R4 hFD hQNd hSC hCopy hVD hAGP hA hB hAS hBE hlt

example (hDI : HDropInputsV3) (hF : HFrameV3)
    (h2c : T0AtV3 (fun M ρ r L => T0S2CompW M ρ r L)) (h2a : T0AtV3 (fun M ρ r L => T0SeedAbsGW M ρ r L))
    (h3c : T0AtV3 (fun M ρ r L => T0S3CompW M ρ r L)) (h3a : T0AtV3 (fun M ρ r L => T0SeedAbsPW M ρ r L))
    (hw : T0AtV3 (fun M ρ r L => T0AbsWeakRes4 M ρ r L))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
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
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res30 hDI hF (hT0_of_comp hDI h2c h2a h3c h3a hw).2 (hT0_of_comp hDI h2c h2a h3c h3a hw).1 hQR hQN hBXU2 hSib3 hVF21 hK6
    hC2R4 hFD hQNd hSC hCopy hVD hAGP hA hB hAS hBE hlt

end Ytosk.AT0
