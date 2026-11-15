import Ytosk.V3AC2Min

/-! Draft, not a root of the library: the C2 entry points plug into `translation_order_res30`.
The hypotheses `hK6`, `hC2R4` and the fields `C2r` of `hVF21` are replaced by the residual `C2QCutB`
(with `hBXU2` and `hSib3`, which the top theorem has anyway, and the two other fields of `hVF21`).
Checked with: leanman check --backend lean -C Ytosk/lean <this file>  (exit 0, 2026-11-16). -/
namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF

example (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))
    -- the two other fields of `hVF21`
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc))
    -- the residual of the case C2
    (hCb : T2AtV3 (fun M ρ => C2At C2QCutB M ρ))
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO) (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (hVF21_of_below_cutB hBXU2 hSib3 hCb hqr hqn)
    Ytosk.AQS.hK6_holds
    (hC2R4_of_cutB hCb) hFD hQNd hSC hCopy hVD hAGP hA hB hAS hBE hlt

end Ytosk.AC2
