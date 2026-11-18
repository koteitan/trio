import Ytosk.V3TopKA
import Ytosk.V3C1Lit

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- The PF chain needs the C2 frame field, independently of C1 component bounds. -/
theorem hPF_of_Q22 (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22Q M ρ)) :
    T2AtV3 (fun M ρ => SeedPFResV3 M ρ) := by
  intro M ρ rk C hz h2
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hSib : HSibColV2 := hSibColV2_of_3 hSib3
  have hCan : HCanon := hCanon_of_hard
    (hCanonHard_of_2 (hCanonHard2_of_3 (hCanonHard3_of_sibCol hSib)))
  have p4 := AQS.seedPFResV3R4_of_C2r hSib C (hVF21 M ρ rk C hz h2).C2rP
  have p3 := seedPFResV3R3_of C.std C.ne I C p4
  have p2 := seedPFResV3R2_of C.std C.ne I C hCan p3
  have p1 := seedPFResV3R_of C.std C.ne I C p2
  exact seedPFResV3_of C.std C.ne I hz h2 p1 (chain_hK AQS.hK6_holds M ρ rk C hz h2)

/-- C1 literal containment and levels supply the seed component bound. -/
theorem hSC_res_c1 (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3) (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22Q M ρ))
    (hNK : T2AtV3 (fun M _ => C1TopNoKid M)) (hLU : T2AtV3 (fun M ρ => C1LitU M ρ))
    (hLev : T2AtV3 (fun M ρ => C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => T2VRASeedCLast2 M ρ)) :
    T2AtV3 (fun M _ => T2VRASeedC M) :=
  hSC_of_lit (chain_hBXU hBXU2) (hPF_of_Q22 hSib3 hVF21) (chain_hK AQS.hK6_holds)
    (fun M ρ rk C hz h2 => c1Lit_of C.std C.ne (coreW C.S C.I) C
      (hNK M ρ rk C hz h2) (hLU M ρ rk C hz h2)) hLev hLast2

end Ytosk.ACpF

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
    (hIn : T2AtV3 (fun M _ => T2CopyK FDInW M))
    (hNK : T2AtV3 (fun M _ => ACpF.C1TopNoKid M))
    (hLU : T2AtV3 (fun M ρ => ACpF.C1LitU M ρ))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hIn hNK hLU hLev hLast2 hCopy hKG3


theorem translation_order_res39
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res38 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hIn
    (hSC_res_c1 hBXU2 hSib3 hVF21 hNK hLU hLev hLast2) hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res49
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res48 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hIn
    (hSC_res_c1 hBXU2 hSib3 hVF21 hNK hLU hLev hLast2) hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.hPF_of_Q22
#print axioms Ytosk.ACpF.hSC_res_c1
#print axioms Ytosk.V3Main.SeedPF.translation_order_res39
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res49
