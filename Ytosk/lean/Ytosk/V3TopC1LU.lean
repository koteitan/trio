/-
**t = 2, C1: the top theorems with `C1LitU` and without `hNK`** (2026-11-20).

`C1UntopShape` (`V3TopC1U.lean`) is false: at the standard matrix
`(0,0,0)(1,1,1)(2,1,1)(2,1,0)(3,1,0)(1,1,1)(2,1,1)` (below SRO, C1 with `r = 0`, `q = 5`, the untopped `c₀ = 1`)
the column `q − 1 = 4` is a grandchild of `c₀`, not a child (`c₀ → 3 → 4`). `C1LitU` holds there. So the top theorems
go back to `translation_order_res40` / `translation_surj_res50`, which take `C1LitU`, with `C1TopNoKid` proved
(`c1TopNoKid_holds`, `V3C1NoKid.lean`).
-/
import Ytosk.V3C1NoKid

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G ACpF
section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22Q M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hLU : T2AtV3 (fun M ρ => ACpF.C1LitU M ρ))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL hLU hLev hLast2 hCopy hKG3

theorem translation_order_res43
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res40 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL
    (fun _ _ _ C _ _ => c1TopNoKid_holds (coreW C.S C.I))
    hLU hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res53
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res50 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL
    (fun _ _ _ C _ _ => c1TopNoKid_holds (coreW C.S C.I))
    hLU hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.V3Main.SeedPF.translation_order_res43
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res53
