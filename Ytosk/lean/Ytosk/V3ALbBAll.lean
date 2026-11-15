/-
**lb-t2-bump: `HCntRoot2` on class bump from its open leaves (2026-11-15, agent LbB).**

Assembly of the files V3ALbBMain (sub-class qn), V3ALbBC (class bump from the base), V3ALbBC1 (base of C1 from
`BumpC1Star`), V3ALbBFlow (`BumpC1Star` from the frame rules):

- `hCntRoot2Bump_of_leaves` : `HCntRoot2Bump` from the order residuals (`HDropV3`, `HFrameV3`, `T2BelowAtV3U2`,
  `HSibColV2`, `SeedVFResV3R21`, `T2VRAQNDom`, `T2VRASeedC`, `Inv3V3` of every standard matrix) and the four open
  statements of class bump: `C1Form`, `C1RuleC`, `C1RuleB` (case C1) and `BumpBase SubC2` (case C2).
- `hCntRoot2Bump_leaves_res` : the same from the 17 order residuals of the top theorem. A wiring check, not a
  top theorem.
-/
import Ytosk.V3ALbBFlow
import Ytosk.V3ALbBWire

namespace Ytosk.ALbB
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- **`HCntRoot2` on class bump** from the order residuals and the open statements of the cases C1 and C2. -/
theorem hCntRoot2Bump_of_leaves (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib : HSibColV2)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hForm : C1Form) (hRC : C1RuleC) (hRB : C1RuleB) (hC2 : BumpBase SubC2) : HCntRoot2Bump :=
  hCntRoot2Bump_of hDV hF hBXU2
    (hCanon_of_hard (hCanonHard_of_2 (hCanonHard2_of_3 (hCanonHard3_of_sibCol hSib)))) hInv
    (hCntRoot2BumpC_of_star hDV hF hBXU2 hSib hVF21 hQNd hSC hInv
      (bumpC1Star_of_rules hForm hRC hRB) hC2)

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

/-- **`HCntRoot2` on class bump** from the 17 order residuals and the open statements of the cases C1 and C2. -/
theorem hCntRoot2Bump_leaves_res (hForm : C1Form) (hRC : C1RuleC) (hRB : C1RuleB)
    (hC2 : BumpBase SubC2) : HCntRoot2Bump :=
  hCntRoot2Bump_of_leaves (hDropV3_of_inputs hDI) hF hBXU2 (hSibColV2_of_3 hSib3) hVF21 hQNd hSC
    (inv3V3_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)
    hForm hRC hRB hC2

end

end Ytosk.ALbB

#print axioms Ytosk.ALbB.hCntRoot2Bump_of_leaves
#print axioms Ytosk.ALbB.hCntRoot2Bump_leaves_res
