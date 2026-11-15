/-
**t = 2: the input `hN` (`T2SmallV3`) from the hypotheses of `translation_order_res30` without `hFD`, `hCopy`, `hVD`
(2026-11-15, agent CpF).**

`hN_of_in` (V3ACpFNoVDom) with the chain facts composed: `chain_hVF` is the chain `SeedVFResV3R21 → SeedVFResV3` of
V3InvRes (its step `seedVFResV3R8_of` uses `hSC`, its step `seedVFResV3R7_of` uses `hQNd`).  `hN_res` takes `hSC`;
`hN_res2` takes the new residuals of `hSC` (`T2VRACDomT`, `T2VRASeedCLast2`) instead.  The residuals of the copy frames
are then `FDIn` (fd-inputs), `KAG2P` (kag-prefix) and `T2VRACopyEsc3` (esc-with-vra); `VDomU` (v-dom) is not used.
-/
import Ytosk.V3ACpFChain
import Ytosk.V3ACpFNoVDom

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem chain_hVF (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M)) :
    T2AtV3 (fun M ρ => SeedVFResV3 M ρ) := by
  intro M ρ rk C hz h2
  have hM := C.std
  have hS := C.ne
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hSib : HSibColV2 := hSibColV2_of_3 hSib3
  have hCanH2 : HCanonHard2 := hCanonHard2_of_3 (hCanonHard3_of_sibCol hSib)
  have hCan : HCanon := hCanon_of_hard (hCanonHard_of_2 hCanH2)
  have h21 := hVF21 M ρ rk C hz h2
  have h20 := seedVFResV3R20_of hSib hM hS I C h21
  have h19 := seedVFResV3R19_of hM hS I C h20
  have h18 := seedVFResV3R18_of hM hS I C h19
  have h17 := seedVFResV3R17_of hM hS I C h18
  have h16 := seedVFResV3R16_of hM hS I C h17
  have h15 := seedVFResV3R15_of hM hS I C h16
  have h14 := seedVFResV3R14_of hM hS I C h15
  have h13 := seedVFResV3R13_of hM hS I h14
  have h12 := seedVFResV3R12_of hM hS I h13
  have h11 := seedVFResV3R11_of hM hS I C h12
  have h10 := seedVFResV3R10_of hM hS I C h11
  have h9 := seedVFResV3R9_of hM hS I C h10
  have h8 := seedVFResV3R8_of (t2BelowAtV3U_of C hz h2 (hBXU2 M ρ rk C hz h2)) hM hS I C hz h2
    hCan (hSC M ρ rk C hz h2) h9
  have h7 := seedVFResV3R7_of I h8 (hQNd M ρ rk C hz h2)
  have h6 := seedVFResV3R6_of hM hS I C h7
  have h5 := seedVFResV3R5_of hM hS I C h6
  have h4 := seedVFResV3R4_of hM hS I h5
  have h3 := seedVFResV3R3_of hM hS I C h4
  have h2' := seedVFResV3R2_of hM hS I C hCan h3
  have h1 := seedVFResV3R_of hM hS I C h2'
  exact seedVFResV3_of hM hS I hz h2 h1 (chain_hK hK6 M ρ rk C hz h2)

/-- **`T2SmallV3`** from the hypotheses `hBXU2`, `hSib3`, `hVF21`, `hK6`, `hC2R4`, `hQNd`, `hSC`, `hAGP` of
`translation_order_res30` and the residuals `FDIn`, `T2VRACopyEsc3`. The hypotheses `hFD`, `hCopy`, `hVD` are not used. -/
theorem hN_res (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))
    (hIn : T2AtV3 (fun M _ => T2CopyK FDIn M))
    (hE3 : T2AtV3 (fun M _ => T2VRACopyEsc3 M)) :
    T2SmallV3 :=
  hN_of_in (chain_hBXU hBXU2) (chain_hFO hK6 hC2R4) (chain_hVF hBXU2 hSib3 hVF21 hK6 hQNd hSC) (chain_hK hK6)
    hQNd hSC (fun M ρ rk C hz h2 => t2VRAK_KAG2_of_P (hAGP M ρ rk C hz h2)) hIn hE3

/-- `hN_res` with the residuals `T2VRACDomT`, `T2VRASeedCLast2` in place of `hSC`. -/
theorem hN_res2 (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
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
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))
    (hIn : T2AtV3 (fun M _ => T2CopyK FDIn M))
    (hE3 : T2AtV3 (fun M _ => T2VRACopyEsc3 M)) :
    T2SmallV3 :=
  hN_res hBXU2 hSib3 hVF21 hK6 hC2R4 hQNd (hSC_res hBXU2 hSib3 hVF21 hK6 hDom hLast2) hAGP hIn hE3

#print axioms chain_hVF
#print axioms hN_res
#print axioms hN_res2

end Ytosk.ACpF
