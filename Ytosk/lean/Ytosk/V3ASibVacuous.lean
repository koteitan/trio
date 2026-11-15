/-
**With the present invariant the hypotheses of the sibling theorems cannot all hold (agent Sib, 2026-11-16).**

Agent QN proved (`V3AQNCex.lean`: `AQN.Cex.not_inv3V3`) that no valuation of the standard matrix `AQN.Cex.N`
(33 columns) has `Inv3V3`: the field `VSmallRAll` fails there.  The joint induction of the sibling comparison gives
`Inv3V3 ∧ SibColW` at every standard matrix, so its hypotheses are jointly inconsistent in each form:

- `engines_hyps_false`: the drop lemma, the frame lemma, the three engine outputs with the sibling comparison as a
  local input (`ExpOutV3S t`), and step monotonicity (`StepMonoV3S`);
- `others_hyps_false`: the 16 residuals of `translation_order_res30` other than `hSib3` (the 17 are inconsistent by
  `AQN.Cex.res30_hyps_false`; since the 16 give the 17th, the 16 are inconsistent as well);
- `others_CpF_hyps_false`: the 14 residuals other than `hSib3`, `hSC`, `hCopy`, with `T2VRACDomT`,
  `T2VRASeedCLast2`, `T2VRACopyEsc3`.

So `hSibColV3_of_others`, `hSibColV3_of_others_CpF` and `hSibColV3_of_engines` are true implications whose
hypotheses cannot all hold: they are the form of the induction for the present fields of `Inv3V3`, not yet a proof of
`HSibColV3`.  The parts of the argument that are about siblings read only the fields `cons`, `good`, `rank` of the
invariant; they are to be repeated when the invariant is repaired.
-/
import Ytosk.V3ASibCpFLast
import Ytosk.V3AQNCex

namespace Ytosk.ASib
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
open Ytosk.ACpF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **The engine outputs with local sibling input, the drop lemma, the frame lemma and step monotonicity cannot all
hold.** -/
theorem engines_hyps_false (hD : HDropV3) (hF : HFrameV3)
    (h0 : ExpOutV3S 0) (h1 : ExpOutV3S 1) (h2 : ExpOutV3S 2) (hMono : StepMonoV3S) : False := by
  obtain ⟨ρ, rk, I, _⟩ := inv3V3_sib_of_engines hD hF h0 h1 h2 hMono Ytosk.AQN.Cex.N Ytosk.AQN.Cex.standard
    Ytosk.AQN.Cex.ne_sro Ytosk.AQN.Cex.ne_nil
  exact Ytosk.AQN.Cex.not_inv3V3 ⟨ρ, rk, I⟩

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
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))
    (hDom : T2AtV3 (fun M ρ => T2VRACDomT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => T2VRASeedCLast2 M ρ))
    (hE3 : T2AtV3 (fun M _ => T2VRACopyEsc3 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP in
/-- **The 16 residuals of `translation_order_res30` other than `hSib3` cannot all hold.** -/
theorem others_hyps_false : False := by
  obtain ⟨ρ, rk, I, _⟩ := inv3V3_sib_of_others hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC
    hCopy hVD hAGP Ytosk.AQN.Cex.N Ytosk.AQN.Cex.standard Ytosk.AQN.Cex.ne_sro Ytosk.AQN.Cex.ne_nil
  exact Ytosk.AQN.Cex.not_inv3V3 ⟨ρ, rk, I⟩

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hVD hAGP hDom hLast2 hE3 in
/-- **The 14 residuals other than `hSib3`, `hSC`, `hCopy`, with the three narrower residuals, cannot all hold.** -/
theorem others_CpF_hyps_false : False := by
  obtain ⟨ρ, rk, I, _⟩ := inv3V3_sib_of_others_CpF hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd
    hVD hAGP hDom hLast2 hE3 Ytosk.AQN.Cex.N Ytosk.AQN.Cex.standard Ytosk.AQN.Cex.ne_sro Ytosk.AQN.Cex.ne_nil
  exact Ytosk.AQN.Cex.not_inv3V3 ⟨ρ, rk, I⟩

end

#print axioms engines_hyps_false
#print axioms others_hyps_false
#print axioms others_CpF_hyps_false

end Ytosk.ASib
