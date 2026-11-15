import Ytosk.V3ASibMonoN
import Ytosk.V3KAG2Prefix
/-! Axioms of the main theorems, printed without `open Classical` (full names), the types of the final theorems,
and a type check that `hSibColV3_of_others` fits the place of `hSib3` in `translation_order_res30` and
`translation_surj_res30` (two `example`s; no top theorem is created or changed). -/
#print axioms Ytosk.ASib.hSibColV3_of_4
#print axioms Ytosk.ASib.hSibColV3_iff_R
#print axioms Ytosk.ASib.sibColW_prefix
#print axioms Ytosk.ASib.sibBase_holds
#print axioms Ytosk.ASib.expOutV3S_2
#print axioms Ytosk.ASib.stepMonoV3_t2
#print axioms Ytosk.ASib.stepMonoV3_t0
#print axioms Ytosk.ASib.stepMonoV3_t1_qr
#print axioms Ytosk.ASib.stepMonoV3_t1_qn
#print axioms Ytosk.ASib.stepMonoV3_t1
#print axioms Ytosk.ASib.sibCopy_t0
#print axioms Ytosk.ASib.sibColW_expand_t2
#print axioms Ytosk.ASib.sibColW_expand_t1
#print axioms Ytosk.ASib.hSibColV3_of_route
#print axioms Ytosk.ASib.hSibColV3_of_route6
#print axioms Ytosk.ASib.hSibColV3_of_route7
#print axioms Ytosk.ASib.stepMonoSib1N_of_qn
#print axioms Ytosk.ASib.hSibColV3_of_others
#check @Ytosk.ASib.hSibColV3_of_others
#check @Ytosk.ASib.stepMonoV3_t1
#check @Ytosk.ASib.stepMonoV3_t0
#check @Ytosk.ASib.stepMonoV3_t2

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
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

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP in
/-- The order theorem with `hSib3` replaced by `hSibColV3_of_others` (type check only). -/
example {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO) (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2
    (Ytosk.ASib.hSibColV3_of_others hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)
    hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP hA hB hAS hBE hlt

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP in
/-- The surjectivity theorem with `hSib3` replaced by `hSibColV3_of_others` (type check only). -/
example (hFS : EvalFSNZ 2) {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) : ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2
    (Ytosk.ASib.hSibColV3_of_others hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)
    hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP hFS hot hvN hlt

end

end Ytosk.V3Main.SeedPF
