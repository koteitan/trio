/-
**The invariant of every standard matrix from the reduced list of residuals (2026-11-16, agent CpF).**

`inv3V3_res30` (V3InvRes) with the residuals `hFD`, `hCopy`, `hVD`, `hAGP` of the copy frames replaced by `FDIn`
(fd-inputs), `KG2T` (the second field of `KAG2`, at the rewriting frames) and `T2VRACopyEsc3` (esc-with-vra):
`inv3V3_resCpF`.  The other hypotheses are those of `translation_order_res30`.  `inv3V3_resCpF2` also replaces `hSC` by
`T2VRACDomT` and `T2VRASeedCLast2`; `inv3V3_resCpF3` takes `FDInLow2` in place of `FDIn`.
(Agent QN proved that the hypotheses of `translation_order_res30` are jointly inconsistent, `AQN.Cex.res30_hyps_false`:
the fields `VSmallRAll` and `FrameClosed` of `Inv3V3` fail at a standard matrix.  These theorems are the form of the
induction for the present fields; they say which statements about the copy frames the induction reads.)
-/
import Ytosk.V3ACpFCopyT
import Ytosk.V3ACpFFDLow

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem chain_hPF3 (hSib3 : HSibColV3) (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ)) :
    T2AtV3 (fun M ρ => SeedPFResV3R3 M ρ) := by
  intro M ρ rk C hz h2
  have hM := C.std
  have hS := C.ne
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hSib : HSibColV2 := hSibColV2_of_3 hSib3
  have p19 := (hVF21 M ρ rk C hz h2).pf
  have p18 := seedPFResV3R18_of hSib hM hS I C p19
  have p17 := seedPFResV3R17_of hM hS I C p18
  have p16 := seedPFResV3R16_of hM hS I C p17
  have p15 := seedPFResV3R15_of hM hS I C p16
  have p14 := seedPFResV3R14_of hM hS I C p15
  have p13 := seedPFResV3R13_of hM hS I C p14
  have p12 := seedPFResV3R12_of hM hS I C p13
  have p11 := seedPFResV3R11_of hM hS I p12
  have p10 := seedPFResV3R10_of hM hS I p11
  have p9 := seedPFResV3R9_of hM hS I C p10
  have p8 := seedPFResV3R8_of hM hS I C p9
  have p7 := seedPFResV3R7_of hM hS I C p8
  have p6 := seedPFResV3R6_of hM hS I C p7
  have p4 := seedPFResV3R4_of hM hS I C p6
  exact seedPFResV3R3_of hM hS I C p4

theorem chain_hC2R (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFO.T2C2RootRel M ρ r L q) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    t2C2RootRel_of3 C.std C.ne (coreW C.S C.I) hz h2 hlen hr hq hqr hncl
      (t2C2RootRel3_of4 (chain_hK4 hK6 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)
        (hC2R4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu))

/-- **Every standard matrix has `Inv3V3`**, from the hypotheses of `translation_order_res30` with `hFD`, `hCopy`, `hVD`,
`hAGP` replaced by `FDIn`, `KG2T`, `T2VRACopyEsc3`. -/
theorem inv3V3_resCpF (hDI : HDropInputsV3) (hF : HFrameV3)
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
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hKG : T2AtV3 (fun M _ => T2VRAK KG2T M))
    (hIn : T2AtV3 (fun M _ => T2CopyK FDIn M))
    (hE3 : T2AtV3 (fun M _ => T2VRACopyEsc3 M)) :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk := by
  have hSib : HSibColV2 := hSibColV2_of_3 hSib3
  have hCan : HCanon := hCanon_of_hard (hCanonHard_of_2 (hCanonHard2_of_3 (hCanonHard3_of_sibCol hSib)))
  exact inv3V3_all (hDropV3_of_inputs hDI) hF (expOutV3_of_core hF (expCore0_of_seedsU hAbsU hSeeds))
    (expOut1_of_step_inputs hF hQR hQN)
    (expOut2_of_inputsU hF (chain_hBXU hBXU2) (chain_hFO hK6 hC2R4)
      (hSF_of4 hCan (chain_hPF3 hSib3 hVF21) (chain_hK hK6) (chain_hC2R hK6 hC2R4))
      (hSP_of4 hCan (chain_hPF3 hSib3 hVF21) (chain_hK hK6) (chain_hC2R hK6 hC2R4))
      (hN_res4 hBXU2 hSib3 hVF21 hK6 hC2R4 hQNd hSC hKG hIn hE3))

/-- `inv3V3_resCpF` with `T2VRACDomT`, `T2VRASeedCLast2` in place of `hSC`. -/
theorem inv3V3_resCpF2 (hDI : HDropInputsV3) (hF : HFrameV3)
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
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hDom : T2AtV3 (fun M ρ => T2VRACDomT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => T2VRASeedCLast2 M ρ))
    (hKG : T2AtV3 (fun M _ => T2VRAK KG2T M))
    (hIn : T2AtV3 (fun M _ => T2CopyK FDIn M))
    (hE3 : T2AtV3 (fun M _ => T2VRACopyEsc3 M)) :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_resCpF hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hQNd
    (hSC_res hBXU2 hSib3 hVF21 hK6 hDom hLast2) hKG hIn hE3

/-- `inv3V3_resCpF2` with `FDInLow2` in place of `FDIn`. -/
theorem inv3V3_resCpF3 (hDI : HDropInputsV3) (hF : HFrameV3)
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
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hDom : T2AtV3 (fun M ρ => T2VRACDomT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => T2VRASeedCLast2 M ρ))
    (hKG : T2AtV3 (fun M _ => T2VRAK KG2T M))
    (hLow : T2AtV3 (fun M _ => T2CopyK FDInLow2 M))
    (hE3 : T2AtV3 (fun M _ => T2VRACopyEsc3 M)) :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_resCpF2 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hQNd hDom hLast2 hKG
    (hIn_of_low2 hLow) hE3

#print axioms inv3V3_resCpF
#print axioms inv3V3_resCpF2
#print axioms inv3V3_resCpF3

end Ytosk.ACpF
