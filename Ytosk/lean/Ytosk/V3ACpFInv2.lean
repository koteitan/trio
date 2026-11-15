/-
**The invariant of every standard matrix from the leaves of agent CpF (2026-11-16).**

`inv3V3_resCpF5` is `inv3V3_res30` (V3InvRes) with the hypotheses `hFD`, `hSC`, `hCopy`, `hVD`, `hAGP` replaced by the open
leaves below the directories fd-shift, vra-seed-c, vra-copy-esc and by the second field of `KAG2` at the rewriting
frames:
- `T2CopyK FDInLow2` (fd-inputs),
- `T2VRACDomT` (c1-last-dom), `T2VRASeedCLast2` (c2-last-frame),
- `T2VRACopyLev` (copy-levels), `T2VRACopyVp2` (copy-level-vp),
- `T2VRAK KG2T` (from `hAGP` by `t2VRAK_KG2T_of_P`).
The other hypotheses are those of `translation_order_res30`.  `inv3V3_resCpF6` takes `C1Lit`, `C1LevT` in place of
`T2VRACDomT` (the second route of c1-last-dom).
-/
import Ytosk.V3ACpFVpRoot
import Ytosk.V3ACpFSeedCLit

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem inv3V3_resCpF5 (hDI : HDropInputsV3) (hF : HFrameV3)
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
    (hLev : T2AtV3 (fun M _ => T2VRACopyLev M))
    (hVp2 : T2AtV3 (fun M _ => T2VRACopyVp2 M)) :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_resCpF4 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hQNd hDom hLast2 hKG hLow
    (hE4_of_lev hLev (hVp_of_2 hVp2))

theorem inv3V3_resCpF6 (hDI : HDropInputsV3) (hF : HFrameV3)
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
    (hLit : T2AtV3 (fun M ρ => C1Lit M ρ)) (hLevT : T2AtV3 (fun M ρ => C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => T2VRASeedCLast2 M ρ))
    (hKG : T2AtV3 (fun M _ => T2VRAK KG2T M))
    (hLow : T2AtV3 (fun M _ => T2CopyK FDInLow2 M))
    (hLev : T2AtV3 (fun M _ => T2VRACopyLev M))
    (hVp2 : T2AtV3 (fun M _ => T2VRACopyVp2 M)) :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk := by
  have hSib : HSibColV2 := hSibColV2_of_3 hSib3
  have hCan : HCanon := hCanon_of_hard (hCanonHard_of_2 (hCanonHard2_of_3 (hCanonHard3_of_sibCol hSib)))
  exact inv3V3_all (hDropV3_of_inputs hDI) hF (expOutV3_of_core hF (expCore0_of_seedsU hAbsU hSeeds))
    (expOut1_of_step_inputs hF hQR hQN)
    (expOut2_of_inputsU hF (chain_hBXU hBXU2) (chain_hFO hK6 hC2R4)
      (hSF_of4 hCan (chain_hPF3 hSib3 hVF21) (chain_hK hK6) (chain_hC2R hK6 hC2R4))
      (hSP_of4 hCan (chain_hPF3 hSib3 hVF21) (chain_hK hK6) (chain_hC2R hK6 hC2R4))
      (hN_res6 hBXU2 hSib3 hVF21 hK6 hC2R4 hQNd (hSC_res_lit hBXU2 hSib3 hVF21 hK6 hLit hLevT hLast2) hKG
        (hIn_of_low2 hLow) (hE4_of_lev hLev (hVp_of_2 hVp2))))

#print axioms inv3V3_resCpF5
#print axioms inv3V3_resCpF6

end Ytosk.ACpF
