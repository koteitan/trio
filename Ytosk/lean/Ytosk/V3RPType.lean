import Ytosk.V3SurjLeaves

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- Whether the rightmost fundamental-sequence path ends at a successor argument. -/
def rpSucc : T → Bool
  | z => false
  | psi a b c =>
    if c ≠ z then rpSucc c
    else if b ≠ z then (if isSucc b = true then true else rpSucc b)
    else if a ≠ z ∧ isSucc a = false then rpSucc a
    else false

private theorem rpSucc_of_cof_big {t μ : T} (hc : cof t = .big μ) : rpSucc t = false := by
  induction t with
  | z => simp [cof] at hc
  | psi a b c iha ihb ihc =>
    cases c with
    | psi c d e => exact ihc hc
    | z =>
      by_cases hb : b = z
      · subst b
        by_cases ha : a = z
        · subst a; simp [cof] at hc
        · by_cases hs : isSucc a = true
          · simp [rpSucc, ha, hs]
          · have hsf : isSucc a = false := Bool.eq_false_iff.mpr hs
            have hca : cof a = .big μ := by simpa [cof, ha, hs] using hc
            simp [rpSucc, ha, hsf, iha hca]
      · by_cases hs : isSucc b = true
        · simp [cof, hb, hs] at hc
        · have hcb : cof b = .big μ := by
            simp only [cof, if_neg hb, if_neg hs] at hc
            cases hbc : cof b <;> simp [hbc] at hc
            split at hc
            · cases hc; rfl
            · contradiction
          simp [rpSucc, hb, hs, ihb hcb]

theorem rpSucc_of_succAt {a b t : T} (h : Ytosk.SuccAt a b t) : rpSucc t = true := by
  induction h with
  | here hb hs => simp [rpSucc, hb, hs]
  | rest _ ih => simpa [rpSucc] using ih
  | arg hb hs _ ih => simp [rpSucc, hb, hs, ih]
  | sub ha hs _ ih => simp [rpSucc, ha, hs, ih]

theorem rpSucc_of_diagAt {a b μ t : T} (h : DiagAt a b μ t) : rpSucc t = false := by
  induction h with
  | here hb hc hμ =>
    simp [rpSucc, hb, not_succ_of_cof_big hc, rpSucc_of_cof_big hc]
  | rest _ ih => simpa [rpSucc] using ih
  | arg hb hs _ ih => simp [rpSucc, hb, hs, ih]
  | sub ha hs _ ih => simp [rpSucc, ha, hs, ih]

/-- The last column type determines where the rightmost value path stops. -/
def RPType : Prop :=
  ∀ A, Std A → A ≠ SRO → A ≠ [] → col A (A.length - 1) ≠ (0, 0, 0) → ∀ tA, Val A tA →
    (rpSucc tA = true ↔ lastTy A ≠ 1)

theorem hNoSucc1_of_RP (h : RPType) : WfCofC3.HNoSucc1 := by
  intro A hA hS hne hz ht tA hv a b hsucc
  exact (h A hA hS hne hz tA hv).mp (rpSucc_of_succAt hsucc) ht

theorem hDiagT1_of_RP (h : RPType) : WfCofH2.HDiagT1 := by
  intro A tA a b μ hh
  obtain ⟨hA, hS, hne, hz, hv, hd⟩ := hh
  by_contra ht
  have hp := (h A hA hS hne hz tA hv).mpr ht
  rw [rpSucc_of_diagAt hd] at hp
  contradiction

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

/-- Surjectivity with the two rightmost-path leaves merged into RPType. -/
theorem translation_surj_res30RP
    (hG : WfCofH2.HGood3) (hRP : RPType)
    (hE : WfCofH3.HEngPath) (hRS : WfCofH3.HRootSP)
    (hDL : WfCofC2.HDiagLoc) (hDS : WfCofC2.HDiagStep)
    (hG0 : WfCofC5.HCntAtG0) (hSt : WfCofC5.HCntStep0)
    (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res30L hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    hG (hDiagT1_of_RP hRP) hE hRS hDL hDS hG0 hSt (hNoSucc1_of_RP hRP) hC hot hvN hlt

end

#print axioms rpSucc_of_succAt
#print axioms rpSucc_of_diagAt
#print axioms hNoSucc1_of_RP
#print axioms hDiagT1_of_RP
#print axioms translation_surj_res30RP

end Ytosk.V3Main.SeedPF
