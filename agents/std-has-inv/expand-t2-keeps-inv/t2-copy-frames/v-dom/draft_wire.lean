/-
Wiring check (agent CpV, 2026-11-16). Not part of the build: this file only checks that the two theorems of this
agent have exactly the types of the hypotheses `hVD` and `hAGP` of `translation_order_res30`.
Check: LEANMAN_TIMEOUT=900 leanman check --backend lean -C <repo>/Ytosk/lean <this file>
(after `leanman build Ytosk.V3ACpVEdgeC`).
-/
import Ytosk.V3ACpVEdgeC

namespace Ytosk.ACpV
open T Classical Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 WfAbsW WfT2X G

example (hDI : HDropInputsV3) (hF : HFrameV3)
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
    -- the residuals of this agent, in place of `hVD` and `hAGP`
    (hR3 : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomUR3 M V V' a Lv u) M))
    (hWC : T2AtV3 (fun M ρ => T2VRAK (fun _ _ _ _ _ u => RootEdgeWC M ρ u) M))
    (hG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => KG3 V a Lv cv u) M))
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy
    (t2VRAK_VDomU_of_R3 hR3) (t2VRAK_KAG2P_of_WC3 hWC hG3) hA hB hAS hBE hlt

end Ytosk.ACpV
