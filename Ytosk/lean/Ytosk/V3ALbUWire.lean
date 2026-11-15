/-
**t = 2, class upg: wiring (2026-11-15, agent LbU).**

- `hCntRoot2Upg_res` : `HCntRoot2Upg` from the 17 order residuals with which `translation_surj_res39` is stated
  (`hDropV3_of_inputs`, `inv3V3_res30`). A wiring check, not a top theorem.
- `HCntRoot2On P` : `HCntRoot2` with the hypothesis `P A` added; `HCntRoot2Upg` is `HCntRoot2On UpgCls`.
- `hCntRoot2_of_cls` : `HCntRoot2` from the three classes `BumpCls`, `UpgCls`, `CntCls` (`cls_exhaustive`).
- `cnt_cls_parts` : in the class `CntCls` the last column is not the bump child of its parent and no column
  upgrades to it (the two parts of the class cnt of V3ALbCMain).
- an `example`: the class upg contains `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(1,1,1)`.
-/
import Ytosk.V3ALbUTop

namespace Ytosk.ALbU
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 WfAbsW WfT2X G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The two parts of the class cnt. -/
theorem cnt_cls_parts {A : Mat} (h : CntCls A) (hE : A ≠ []) :
    (∀ q, par A 0 (A.length - 1) = some q → col A (A.length - 1) ≠ bump A q) ∧
    (∀ i, upg A i ≠ some (A.length - 1)) :=
  ⟨fun q hq hb => h.1 ⟨q, hq, hb⟩, cnt_no_upg h hE⟩

/-- The class upg is not empty: the smallest instance found by the probes. -/
example : UpgCls [(0,0,0),(1,1,1),(2,1,1),(3,1,0),(1,1,1),(2,1,1),(2,1,0),(1,1,1)] := by
  refine ⟨?_, by decide⟩
  rintro ⟨q, hq, hb⟩
  have h0 : par [(0,0,0),(1,1,1),(2,1,1),(3,1,0),(1,1,1),(2,1,1),(2,1,0),(1,1,1)] 0 7 = some 0 := by decide
  have hq' : par [(0,0,0),(1,1,1),(2,1,1),(3,1,0),(1,1,1),(2,1,1),(2,1,0),(1,1,1)] 0 7 = some q := hq
  rw [h0] at hq'; cases hq'
  revert hb; decide

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 in
/-- **`HCntRoot2` restricted to the matrices with `P`.** -/
def HCntRoot2On (P : Mat → Prop) : Prop :=
  ∀ A, Std A → A ≠ SRO → A ≠ [] → col A (A.length - 1) ≠ (0, 0, 0) → lastTy A = 2 → P A →
    ∀ tA, Val A tA → ∀ a b, SuccAt a b tA → ∀ ρA rkA, Cons A ρA → Rk A rkA →
    ∀ k σ rk, Cons (expand A (k + 2)) σ → Rk (expand A (k + 2)) rk →
    ∀ Rt, Anc0 A Rt (A.length - 1) → col A Rt = (0, 0, 0) →
      (∀ j, Rt < j → j ≤ A.length - 1 → entry A 0 j ≠ 0) →
      fsD (ρA.o Rt) (natT k) ≤ σ.o Rt

theorem hCntRoot2Upg_on (h : HCntRoot2Upg) : HCntRoot2On UpgCls := h

/-- **`HCntRoot2` from the three classes.** -/
theorem hCntRoot2_of_cls (hB : HCntRoot2On BumpCls) (hU : HCntRoot2On UpgCls) (hC : HCntRoot2On CntCls) :
    WfCofC3.HCntRoot2 := by
  intro A hAs hS hE hz ht tA hv a b hSA ρA rkA hCA hRA k σ rk hCN hRN Rt hRA0 hR0 hRl
  rcases cls_exhaustive A with h | h | h
  · exact hB A hAs hS hE hz ht h tA hv a b hSA ρA rkA hCA hRA k σ rk hCN hRN Rt hRA0 hR0 hRl
  · exact hU A hAs hS hE hz ht h tA hv a b hSA ρA rkA hCA hRA k σ rk hCN hRN Rt hRA0 hR0 hRl
  · exact hC A hAs hS hE hz ht h tA hv a b hSA ρA rkA hCA hRA k σ rk hCN hRN Rt hRA0 hR0 hRl

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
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
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP

/-- **`HCntRoot2` on class upg** from the 17 order residuals. -/
theorem hCntRoot2Upg_res : HCntRoot2Upg :=
  hCntRoot2Upg_holds (hDropV3_of_inputs hDI) hF hBXU2
    (inv3V3_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)

end

end Ytosk.ALbU

#print axioms Ytosk.ALbU.hCntRoot2_of_cls
#print axioms Ytosk.ALbU.hCntRoot2Upg_res
