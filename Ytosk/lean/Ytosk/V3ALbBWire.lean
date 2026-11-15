/-
**lb-t2-bump: `HCntRoot2BumpQn` from the order residuals of the top theorem (2026-11-15, agent LbB).**

`hCntRoot2BumpQn_of` (V3ALbBMain) takes `HDropV3`, `HFrameV3`, `T2BelowAtV3U2`, `HCanon` and `Inv3V3` of every
standard matrix. Here these are obtained from the 17 order residuals with which `translation_surj_res39` is stated
(`hDropV3_of_inputs`, `inv3V3_res30`; `HCanon` from `HSibColV3`). This is a wiring check, not a top theorem.
-/
import Ytosk.V3ALbBMain

namespace Ytosk.ALbB
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 WfAbsW WfT2X G

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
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

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP

/-- **`HCntRoot2` on the sub-class qn of class bump** from the 17 order residuals. -/
theorem hCntRoot2BumpQn_res : HCntRoot2BumpQn :=
  hCntRoot2BumpQn_of (hDropV3_of_inputs hDI) hF hBXU2
    (hCanon_of_hard (hCanonHard_of_2 (hCanonHard2_of_3 (hCanonHard3_of_sibCol (hSibColV2_of_3 hSib3)))))
    (inv3V3_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)

/-- **`HCntRoot2` on class bump** from the 17 order residuals and the sub-class C. -/
theorem hCntRoot2Bump_res (hC : HCntRoot2BumpC) : HCntRoot2Bump :=
  hCntRoot2Bump_of_sub
    (hCntRoot2BumpQn_res hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP) hC

end

end Ytosk.ALbB

#print axioms Ytosk.ALbB.hCntRoot2BumpQn_res
#print axioms Ytosk.ALbB.hCntRoot2Bump_res
