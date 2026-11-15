import Ytosk.V3DiagBumpTop

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- A row-1 parent cannot itself be a bump child, whose row 2 would be one. -/
theorem badRoot_not_bump_child {M : Mat} (S : SInv M) {x r c : Nat}
    (hx : x < M.length) (hr : par M 1 x = some r) : col M r ≠ bump M c := by
  intro hb
  have hr2 : entry M 2 r = 1 := e2_of_col hb
  exact no_par1_of_e2 S.z1c hx hr2 hr

/-- The remaining value inequality: a strict ancestor which is a bump child
has a different o-argument from the bad root in a diagonal case. -/
def HDiagBumpArgNe : Prop :=
  ∀ A tA a b μ, DiagCase A tA a b μ → ∀ r, BRoot A r → ∀ ρ rk, Cons A ρ → Rk A rk →
    ∀ c d, par A 0 d = some c → Anc0 A d r → d < r → col A d = bump A c →
      ∀ Bd Br, ρ.o d = psi (ρ.v d) Bd z → ρ.o r = psi (ρ.v r) Br z → Bd ≠ Br

/-- Argument separation discharges the former top-node residual. The equal-root case is impossible. -/
theorem hDiagStepBumpTop_of_argNe (hGood : WfCofH2.HGood3) (hArg : HDiagBumpArgNe) :
    HDiagStepBumpTop := by
  intro A tA a b μ hcase r hr ρ rk hC hR c d hpd hdr hb B ν ho hD
  have ht := hDiagT1_of_RP (rpType_holds hGood) A tA a b μ hcase
  obtain ⟨hA, hS, hne, hz, hv, hdiag⟩ := hcase
  have hcase : DiagCase A tA a b μ := ⟨hA, hS, hne, hz, hv, hdiag⟩
  have hG := hGood A ρ rk hA hS hne hC hR
  have hlen : 0 < A.length := List.length_pos_of_ne_nil hne
  have hx : A.length - 1 + 1 = A.length := by omega
  have hx2 : entry A 2 (A.length - 1) = 0 := by
    unfold lastTy at ht
    split at ht <;> omega
  have h1 : par A 1 (A.length - 1) = some r := by
    simpa only [BRoot, ht] using hr
  have hX := (sInvXJ_std hA hS).1
  have hneDR : d ≠ r := by
    intro he
    subst d
    exact badRoot_not_bump_child hX.toSInv (by omega) h1 hb
  have hdrlt : d < r := lt_of_le_of_ne hdr.le hneDR
  obtain ⟨Br, hrO, hB, _, _⟩ := ancestor_top_signature hX hC hG hR hx h1 hx2 hdr hD
  exact False.elim (hArg A tA a b μ hcase r hr ρ rk hC hR c d hpd hdr hdrlt hb B Br ho hrO hB)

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

/-- Surjectivity with the top-node residual replaced by strict-ancestor argument separation. -/
theorem translation_surj_res35
    (hE : WfCofH3.HEngPath) (hArg : HDiagBumpArgNe)
    (hG0 : WfCofC5.HCntAtG0) (hSt : WfCofC5.HCntStep0)
    (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res34 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP hE
    (hDiagStepBumpTop_of_argNe (hGood3_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP) hArg)
    hG0 hSt hC hot hvN hlt

end

#print axioms badRoot_not_bump_child
#print axioms hDiagStepBumpTop_of_argNe
#print axioms translation_surj_res35

end Ytosk.V3Main.SeedPF
