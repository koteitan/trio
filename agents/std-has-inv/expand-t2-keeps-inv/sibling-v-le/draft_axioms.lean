import Ytosk.V3ASibCpFLast
import Ytosk.V3ASibVacuous
import Ytosk.V3ASibKBasic
import Ytosk.V3ASibKW
import Ytosk.V3ASibGood
import Ytosk.V3KAG2Prefix
/-! Axioms of the main theorems, printed without `open Classical` (full names), the types of the final theorems,
and type checks (`example`s; no top theorem is created or changed):
- `hSibColV3_of_others` fits the place of `hSib3` in `translation_order_res30` and `translation_surj_res30`;
- with `hSibColV3_of_others_CpF`, `ACpF.hSC_res` and `ACpF.hCopy_res2`, the order theorem follows from the residuals
  other than `hSib3`, `hSC`, `hCopy` and the three narrower residuals of agent CpF, without a cycle. -/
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
#print axioms Ytosk.ASib.stepMonoV3_all
#print axioms Ytosk.ASib.inv3V3_sib_of_engines
#print axioms Ytosk.ASib.hSibColV3_of_engines
#print axioms Ytosk.ASib.inv3V3_sib_of_others
#print axioms Ytosk.ASib.expOut2_at
#print axioms Ytosk.ASib.stepMono_t2_at
#print axioms Ytosk.ASib.inv3V3_sib_of_localS
#print axioms Ytosk.ASib.hSibColV3_of_localS
#print axioms Ytosk.ASib.seedPF_at
#print axioms Ytosk.ASib.seedVF_at
#print axioms Ytosk.ASib.copyEsc2_at
#print axioms Ytosk.ASib.inv3V3_sib_of_others_CpF
#print axioms Ytosk.ASib.hSibColV3_of_others_CpF
#print axioms Ytosk.ASib.hSibColV3_of_others_last
#print axioms Ytosk.ASib.hSibColV3_of_others_lit
#print axioms Ytosk.ASib.engines_hyps_false
#print axioms Ytosk.ASib.others_hyps_false
#print axioms Ytosk.ASib.others_CpF_hyps_false
#print axioms Ytosk.ASib.K.inv3V3_sib_of_engines
#print axioms Ytosk.ASib.K.hSibColV3_of_engines
#print axioms Ytosk.ASib.K.hSibColV3_of_engines_V3
#print axioms Ytosk.ASib.K.hBaseK_basic
#print axioms Ytosk.ASib.K.hSibColV3_of_basic
#print axioms Ytosk.ASib.KW.inv3V3_sib_of_engines
#print axioms Ytosk.ASib.KW.hSibColV3_of_engines
#print axioms Ytosk.ASib.KW.hSibColV3_of_engines_V3
#print axioms Ytosk.ASib.KW.hBaseK_basic
#print axioms Ytosk.ASib.KW.hSibColV3_of_basic
#print axioms Ytosk.ASib.KW.t2CopyRes_basic
#print axioms Ytosk.ASib.KW.hSibColV3_of_inv
#print axioms Ytosk.ASib.KW.hSibColV3_of_good
#print axioms Ytosk.ASib.KW.sibColW_of_good_mono
#print axioms Ytosk.ASib.KW.hSibColV3_of_good_mono
#check @Ytosk.ASib.KW.hSibColV3_of_good_mono
#check @Ytosk.ASib.KW.sibColW_of_good_mono
#check @Ytosk.ASib.KW.hSibColV3_of_inv
#print Ytosk.ASib.KW.HGood
#print Ytosk.ASib.KW.HVMono
#check @Ytosk.ASib.KW.hSibColV3_of_engines
#check @Ytosk.ASib.KW.hSibColV3_of_basic
#print Ytosk.ASib.KW.HDropK
#print Ytosk.ASib.KW.HPreK
#print Ytosk.ASib.KW.ExpOutV3S
#print Ytosk.ASib.KW.StepMonoV3S
#check @Ytosk.ASib.K.hSibColV3_of_engines
#check @Ytosk.ASib.K.inv3V3_sib_of_engines
#check @Ytosk.ASib.K.hSibColV3_of_basic
#print Ytosk.ASib.K.HDropK
#print Ytosk.ASib.K.HPreK
#print Ytosk.ASib.K.HBaseK
#print Ytosk.ASib.K.HCopy2K
#print Ytosk.ASib.K.ExpOutV3S
#print Ytosk.ASib.K.StepMonoV3S
#check @Ytosk.ASib.others_hyps_false
#check @Ytosk.ASib.hSibColV3_of_others
#check @Ytosk.ASib.hSibColV3_of_engines
#check @Ytosk.ASib.hSibColV3_of_others_CpF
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
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))
    (hDom : T2AtV3 (fun M ρ => Ytosk.ACpF.T2VRACDomT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => Ytosk.ACpF.T2VRASeedCLast2 M ρ))
    (hE3 : T2AtV3 (fun M _ => Ytosk.ACpF.T2VRACopyEsc3 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hVD hAGP hDom hLast2 hE3 in
/-- The order theorem without `hSib3`, `hSC`, `hCopy` (type check only): `HSibColV3` first, then the reductions of
agent CpF that take it. -/
example {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO) (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  have hSib : HSibColV3 := Ytosk.ASib.hSibColV3_of_others_CpF hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4
    hFD hQNd hVD hAGP hDom hLast2 hE3
  translation_order_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib hVF21 hK6 hC2R4 hFD hQNd
    (Ytosk.ACpF.hSC_res hBXU2 hSib hVF21 hK6 hDom hLast2)
    (Ytosk.ACpF.hCopy_res2 hBXU2 hSib hVF21 hK6 hQNd hDom hLast2 hVD hAGP hE3)
    hVD hAGP hA hB hAS hBE hlt

end

end Ytosk.V3Main.SeedPF
