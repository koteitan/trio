/-
**fd-shift, vra-seed-c, vra-copy-esc: the three reductions with the hypotheses of `translation_order_res30`
(2026-11-15, agent CpF).**

`hFD_of_in`, `hSC_of_dom` and `hCopy_of_esc3` take three facts that are not hypotheses of the top theorem but are derived
from them along the chain `inv3V3_res … inv3V3_res30` (V3InvRes): `T2BelowAtV3U`, the standard form of the states at the
seed frames (`T2SeedFrames QFO`), the bundle `SeedPFResV3` and the C2 residual `C2Kids`.  Here these derivations are
composed (`chain_hBXU`, `chain_hK`, `chain_hFO`, `chain_hPF`), so that the three targets are stated with hypotheses of
`translation_order_res30` and the new residuals only.  `chain_hPF` does not use `hSC` (the only step of the chain that
uses `hSC`, `seedVFResV3R8_of`, passes the field `pf` through unchanged).
-/
import Ytosk.V3ACpFFDIn
import Ytosk.V3ACpFSeedCDom
import Ytosk.V3ACpFCopyEsc3

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem chain_hBXU (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) : T2AtV3 T2BelowAtV3U :=
  fun M ρ rk C hz h2 => t2BelowAtV3U_of C hz h2 (hBXU2 M ρ rk C hz h2)

theorem chain_hK4 (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ)) : T2AtV3 (fun M ρ => C2Kids4 M ρ) :=
  fun M ρ rk C hz h2 => c2Kids4_of5 C.std C.ne (coreW C.S C.I) hz h2
    (c2Kids5_of6 C.std C.ne (coreW C.S C.I) hz h2 (hK6 M ρ rk C hz h2))

theorem chain_hK (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ)) : T2AtV3 (fun M ρ => C2Kids M ρ) :=
  fun M ρ rk C hz h2 => c2Kids_of3 C.std C.ne (coreW C.S C.I) hz h2
    (c2Kids3_of4 C.std C.ne (coreW C.S C.I) hz h2 (chain_hK4 hK6 M ρ rk C hz h2))

theorem chain_hFO (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q)) :
    T2AtV3 (fun M _ => T2SeedFrames QFO M) :=
  SeedFO.hFO_of_C2rel (fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    t2C2RootRel_of3 C.std C.ne (coreW C.S C.I) hz h2 hlen hr hq hqr hncl
      (t2C2RootRel3_of4 (chain_hK4 hK6 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)
        (hC2R4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)))

theorem chain_hPF (hSib3 : HSibColV3) (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ)) : T2AtV3 (fun M ρ => SeedPFResV3 M ρ) := by
  intro M ρ rk C hz h2
  have hM := C.std
  have hS := C.ne
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hSib : HSibColV2 := hSibColV2_of_3 hSib3
  have hCan : HCanon := hCanon_of_hard (hCanonHard_of_2 (hCanonHard2_of_3 (hCanonHard3_of_sibCol hSib)))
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
  have p3 := seedPFResV3R3_of hM hS I C p4
  have p2 := seedPFResV3R2_of hM hS I C hCan p3
  have p1 := seedPFResV3R_of hM hS I C p2
  exact seedPFResV3_of hM hS I hz h2 p1 (chain_hK hK6 M ρ rk C hz h2)

/-- **`hFD`** from the residuals `hBXU2`, `hK6`, `hC2R4`, `hAGP` of `translation_order_res30` and the new residual
`FDIn` at the rewriting copy frames. -/
theorem hFD_res (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))
    (hIn : T2AtV3 (fun M _ => T2CopyK FDIn M)) :
    T2AtV3 (fun M _ => T2CopyK FDshAt M) :=
  hFD_of_in (chain_hBXU hBXU2) (chain_hFO hK6 hC2R4) hAGP hIn

/-- **`hSC`** from the residuals `hBXU2`, `hSib3`, `hVF21`, `hK6` of `translation_order_res30` and the new residuals
`T2VRACDomT` (C1) and `T2VRASeedCLast2` (C2). -/
theorem hSC_res (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hDom : T2AtV3 (fun M ρ => T2VRACDomT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => T2VRASeedCLast2 M ρ)) :
    T2AtV3 (fun M _ => T2VRASeedC M) :=
  hSC_of_dom (chain_hBXU hBXU2) (chain_hPF hSib3 hVF21 hK6) (chain_hK hK6) hDom hLast2

/-- **`hCopy`** from the residuals `hBXU2`, `hSib3`, `hVF21`, `hK6`, `hQNd`, `hSC`, `hVD`, `hAGP` of
`translation_order_res30` and the new residual `T2VRACopyEsc3`. -/
theorem hCopy_res (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))
    (hE3 : T2AtV3 (fun M _ => T2VRACopyEsc3 M)) :
    T2AtV3 (fun M _ => T2VRACopyEsc2 M) :=
  hCopy_of_esc3 (chain_hBXU hBXU2) (chain_hPF hSib3 hVF21 hK6) (chain_hK hK6) hQNd hSC hVD hAGP hE3

/-- `hCopy` with the new residuals of `hSC` in place of `hSC`. -/
theorem hCopy_res2 (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hDom : T2AtV3 (fun M ρ => T2VRACDomT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => T2VRASeedCLast2 M ρ))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))
    (hE3 : T2AtV3 (fun M _ => T2VRACopyEsc3 M)) :
    T2AtV3 (fun M _ => T2VRACopyEsc2 M) :=
  hCopy_res hBXU2 hSib3 hVF21 hK6 hQNd (hSC_res hBXU2 hSib3 hVF21 hK6 hDom hLast2) hVD hAGP hE3

#print axioms chain_hPF
#print axioms chain_hFO
#print axioms hFD_res
#print axioms hSC_res
#print axioms hCopy_res
#print axioms hCopy_res2

end Ytosk.ACpF
