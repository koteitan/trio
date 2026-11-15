/-
**lb-t2-bump: `HCntRoot2` on class bump from its open statements, final form (2026-11-15, agent LbB).**

- `hCntRoot2Bump_fin` : `HCntRoot2Bump` from the order residuals (`HDropV3`, `HFrameV3`, `T2BelowAtV3U2`, `HSibColV2`,
  `SeedVFResV3R21`, `T2VRAQNDom`, `T2VRASeedC`, `Inv3V3` of every standard matrix) and the four open statements:
  `TermTCo`, `TermTCarg` (statements about terms), `C1RuleB` (the rule of the last bump child, case C1) and
  `BumpBase SubC2` (the base of the case C2).
-/
import Ytosk.V3ALbBRuleC

namespace Ytosk.ALbB
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- **`HCntRoot2` on class bump** from the order residuals and the four open statements. -/
theorem hCntRoot2Bump_fin (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib : HSibColV2)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hTo : TermTCo) (hTa : TermTCarg) (hRB : C1RuleB) (hC2 : BumpBase SubC2) : HCntRoot2Bump :=
  hCntRoot2Bump_of_leaves3 hDV hF hBXU2 hSib hVF21 hQNd hSC hInv (c1RuleC_of_terms hTo hTa) hRB hC2

end Ytosk.ALbB

#print axioms Ytosk.ALbB.hCntRoot2Bump_fin
