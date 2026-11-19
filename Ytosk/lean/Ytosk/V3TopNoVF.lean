/-
**The top theorems without `hVF21`** (2026-11-20).

`SeedVFResV3R22Q` has two fields, the C2 frames `QPF` and `QVF` of `r`; both follow from `hBXU2`, `hSib3` and the cut
`C2QCutB` (`hC2r_QPF_of_below_cutB`, `hC2r_QVF_of_below_cutB`, `V3AC2QCutB.lean`), and `C2QCutB` follows from
`hC2Path`, `hC2Side` (`hCutB_of_chain`, `V3C2ChainAsm.lean`). So `translation_order_res48` / `translation_surj_res58`
no longer need `hVF21`.
-/
import Ytosk.V3C2ChainAsm

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G ACpF

/-- `hVF21` from `hBXU2`, `hSib3` and the two C2 chain residuals. -/
theorem hVF21_of_chain (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib3 : HSibColV3)
    (hC2Path : T2AtV3 (fun M ρ => AC2.C2At (fun M _ r L q => AC2.C2ChainShape M r L q) M ρ))
    (hC2Side : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainSides M ρ)) :
    T2AtV3 (fun M ρ => SeedVFResV3R22Q M ρ) := fun M ρ rk C hz h2 =>
  ⟨AC2.hC2r_QPF_of_below_cutB hBXU2 hSib3 (AC2.hCutB_of_chain hC2Path hC2Side) M ρ rk C hz h2,
   AC2.hC2r_QVF_of_below_cutB hBXU2 hSib3 (AC2.hCutB_of_chain hC2Path hC2Side) M ρ rk C hz h2⟩

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hC2Path : T2AtV3 (fun M ρ => AC2.C2At (fun M _ r L q => AC2.C2ChainShape M r L q) M ρ))
    (hC2Side : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainSides M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2Path hC2Side hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res49
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res48 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (hVF21_of_chain hBXU2 hSib3 hC2Path hC2Side) hC2Path hC2Side hInL hP
    hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res59
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res58 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (hVF21_of_chain hBXU2 hSib3 hC2Path hC2Side) hC2Path hC2Side hInL hP
    hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.V3Main.SeedPF.hVF21_of_chain
#print axioms Ytosk.V3Main.SeedPF.translation_order_res49
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res59
