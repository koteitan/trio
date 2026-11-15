/-
**Assembly sketch for the orchestrator (agent QS, 2026-11-15). Not part of the build.**

Order preservation, "every standard matrix has `Inv3V3`" and surjectivity from the hypotheses of
`translation_order_res30` (and `HCntRoot2` for surjectivity, as in `translation_surj_res39`) with
  `hVF21`  replaced by  `hVF21Q : T2AtV3 (fun M ρ => SeedVFResV3R21Q M ρ)`   (no `pf.qr`, i.e. no `QRNoSwitchD`),
  `hK6`    removed                                                            (`hK6_holds`, `V3AQSC2Chain.lean`).
`order_noqr` goes through `translation_order_res10` (the level of `SeedVFResV3R5`); `inv3V3_noqr` goes through
`inv3V3_all`, because the theorems `inv3V3_res…res29` of `V3InvRes.lean` are private; `surj_noqr` repeats the chain
`translation_surj_res30L` … `res39` on top of these two.
Check: LEANMAN_TIMEOUT=900 leanman check --backend lean -C <repo>/Ytosk/lean <this file>
(the modules `Ytosk.V3AQSQRFree` and `Ytosk.V3AQSC2Chain` have to be built first).
-/
import Ytosk.V3AQSQRFree
import Ytosk.V3AQSC2Chain
import Ytosk.V3LBT0B

namespace Ytosk.AQS
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21Q : T2AtV3 (fun M ρ => SeedVFResV3R21Q M ρ))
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

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21Q hC2R4 hFD hQNd hSC hCopy hVD hAGP

/-- Order preservation below SRO without `QRNoSwitchD` and without `C2Kids6`. -/
theorem order_noqr
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res10 hDI hF hAbsU hSeeds hQR hQN hBXU2
    (hCanonHard2_of_3 (hCanonHard3_of_sibCol (hSibColV2_of_3 hSib3)))
    (hVF5_of_Q hSib3 hBXU2 hQNd hSC hVF21Q)
    (fun M ρ rk C hz h2 => c2Kids5_of6 C.std C.ne (coreW C.S C.I) hz h2 (hK6_holds M ρ rk C hz h2))
    hC2R4 hFD hQNd hSC hCopy hVD
    (fun M ρ rk C hz h2 => t2VRAK_KAG2_of_P (hAGP M ρ rk C hz h2)) hA hB hAS hBE hlt

/-- Every standard matrix (`≠ SRO`, `≠ []`) has `Inv3V3`, without `QRNoSwitchD` and without `C2Kids6`. -/
theorem inv3V3_noqr : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk := by
  have hCanH2 : HCanonHard2 := hCanonHard2_of_3 (hCanonHard3_of_sibCol (hSibColV2_of_3 hSib3))
  have hCan : HCanon := hCanon_of_hard (hCanonHard_of_2 hCanH2)
  have hBXU : T2AtV3 T2BelowAtV3U := fun M ρ rk C hz h2 => t2BelowAtV3U_of C hz h2 (hBXU2 M ρ rk C hz h2)
  have hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ) := fun M ρ rk C hz h2 =>
    c2Kids5_of6 C.std C.ne (coreW C.S C.I) hz h2 (hK6_holds M ρ rk C hz h2)
  have hK4 : T2AtV3 (fun M ρ => C2Kids4 M ρ) := fun M ρ rk C hz h2 =>
    c2Kids4_of5 C.std C.ne (coreW C.S C.I) hz h2 (hK5 M ρ rk C hz h2)
  have hK3 : T2AtV3 (fun M ρ => C2Kids3 M ρ) := fun M ρ rk C hz h2 =>
    c2Kids3_of4 C.std C.ne (coreW C.S C.I) hz h2 (hK4 M ρ rk C hz h2)
  have hK : T2AtV3 (fun M ρ => C2Kids M ρ) := fun M ρ rk C hz h2 =>
    c2Kids_of3 C.std C.ne (coreW C.S C.I) hz h2 (hK3 M ρ rk C hz h2)
  have hC2R3 := fun M ρ rk (C : StepCtx3 M ρ rk) hz h2 r L q k hlen hr hq hqr hncl hu => t2C2RootRel3_of4
      (hK4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu) (hC2R4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)
  have hC2R := fun M ρ rk (C : StepCtx3 M ρ rk) hz h2 r L q k hlen hr hq hqr hncl hu =>
    t2C2RootRel_of3 C.std C.ne (coreW C.S C.I) hz h2
      hlen hr hq hqr hncl (hC2R3 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)
  have hVF5 := hVF5_of_Q hSib3 hBXU2 hQNd hSC hVF21Q
  have hVF4 : T2AtV3 (fun M ρ => SeedVFResV3R4 M ρ) := fun M ρ rk C hz h2 =>
    seedVFResV3R4_of C.std C.ne (coreW C.S C.I) (hVF5 M ρ rk C hz h2)
  have hVF3 : T2AtV3 (fun M ρ => SeedVFResV3R3 M ρ) := fun M ρ rk C hz h2 =>
    seedVFResV3R3_of C.std C.ne (coreW C.S C.I) C (hVF4 M ρ rk C hz h2)
  have hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M) := fun M ρ rk C hz h2 => t2VRAK_KAG2_of_P (hAGP M ρ rk C hz h2)
  exact inv3V3_all (hDropV3_of_inputs hDI) hF (expOutV3_of_core hF (expCore0_of_seedsU hAbsU hSeeds))
    (expOut1_of_step_inputs hF hQR hQN)
    (expOut2_of_inputsU hF hBXU (SeedFO.hFO_of_C2rel hC2R)
      (hSF_of4 hCan (fun M ρ rk C hz h2 => (hVF3 M ρ rk C hz h2).pf) hK hC2R)
      (hSP_of4 hCan (fun M ρ rk C hz h2 => (hVF3 M ρ rk C hz h2).pf) hK hC2R)
      (hN_of8 hCan hBXU hVF3 hFD hK hQNd hSC hCopy hVD hAG))

/-- Surjectivity below SRO from the same hypotheses and `HCntRoot2`: the chain `translation_surj_res30L` …
`translation_surj_res39` with the two gateway statements replaced by `order_noqr` and `inv3V3_noqr`. -/
theorem surj_noqr (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t := by
  have hinv := inv3V3_noqr hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21Q hC2R4 hFD hQNd hSC hCopy hVD hAGP
  have hG : WfCofH2.HGood3 := by
    intro M ρ rk hM hS hne hC hR
    obtain ⟨σ, rkS, I⟩ := hinv M hM hS hne
    exact good3_congr I.good (agree_of_cons I.cons hC I.rank)
  have hRS : WfCofH3.HRootSP := by
    intro M ρ rk hM hC hR
    by_cases hS : M = SRO
    · subst M
      exact False.elim (not_val_SRO (root SRO ρ) ⟨ρ, rk, hC, hR, rfl⟩)
    · by_cases he : M = []
      · subst M
        simp [roots]
      · obtain ⟨σ, rkS, I⟩ := hinv M hM hS he
        have hagree := agree_of_cons I.cons hC I.rank
        exact ⟨rootS_congr I.rootS hagree, rootP_congr I.rootP hagree⟩
  have hD3 := desc3_of_order (fun hA hB hAS hBE hlt =>
    order_noqr hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21Q hC2R4 hFD hQNd hSC hCopy hVD hAGP hA hB hAS hBE hlt)
  have hT := hDiagT1_of_RP (rpType_holds hG)
  have hE : WfCofH3.HEngPath := LB.hEngPath_of (hDropV3_of_inputs hDI) hF hQR hinv hD3 hT
  have hBB := LB.hT0BaseB_of (hDropV3_of_inputs hDI) hF hSeeds hinv
  have hBP := LB.hT0BaseP_of (hDropV3_of_inputs hDI) hF hSeeds hinv
  have hG0 := LB.hCntAtG0_of (hDropV3_of_inputs hDI) hF hSeeds hinv hBB hBP
  have hSt := LB.hCntStep0_of (hDropV3_of_inputs hDI) hF hSeeds hinv hBB hBP
  exact WfCofC5.surj_of_C5 hD3 hG hT hE hRS (hDiagLoc_holds hG)
    (hDiagStep_of_BT (hDiagStepBumpTop_of_argNe hG (hDiagBumpArgNe_holds hG)) hG) hG0 hSt
    (hNoSucc1_of_RP (rpType_holds hG)) hC hot hvN hlt

end

#print axioms order_noqr
#print axioms inv3V3_noqr
#print axioms surj_noqr

end Ytosk.AQS
