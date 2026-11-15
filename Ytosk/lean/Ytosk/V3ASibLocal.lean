/-
**The engine output of `t = 2` with the sibling comparison as a local input (agent Sib, 2026-11-15).**

The proof of `ExpOutV3 2` from the order residuals (`inv3V3_res30`) takes the global `HSibColV3`, but reads it
at three places only, at the step matrix `M` and at `M.take x`:

- `seedVFResV3R20_of` (`SibColW M ρ`, for `DecPSibM`),
- `seedVFResV3R8_of` (`CanonicalNeed` of `M.take x`, for `T2SeedCBig`),
- `seedVFResV3R2_of` (`CanonicalNeed` of `M` and of `M.take x`).

Here the three lemmas are restated with these local facts (`…_ofL`), and the conversions of the other residuals
are repeated at one step (`expOutV3S_2`).  With the joint induction of `V3ASibCarry` this gives `HSibColV3` from
the other order residuals, `StepMonoSibV3` and `SibCopyU4` (`hSibColV3_of_route`).
-/
import Ytosk.V3InvRes
import Ytosk.V3ASibBase

namespace Ytosk.ASib
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF

/-- `CanonicalNeed` from the sibling comparison. -/
theorem canonicalNeed_of_sibColW {N : Mat} {τ : Valn} (hX : SInvX N) (hW : SibColW N τ) :
    SibConsumer.CanonicalNeed N τ := by
  intro p a b ha hb hab hnext ha1 ha2 _ hb1 hb2 _ _ _ _ _
  apply hW p a b ha hb hab hnext
  rw [entry_col N a, entry_col N b,
    hX.r0p a p (mem_children_iff.mp ha).2, hX.r0p b p (mem_children_iff.mp hb).2,
    ha1, hb1, ha2, hb2]

/-- `seedPFResV3R18_of` with the sibling comparison of `M`. -/
theorem seedPFResV3R18_ofL {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (hW : SibColW M ρ) (h : SeedPFResV3R19 M ρ) : SeedPFResV3R18 M ρ :=
  ⟨h.qr, fun r L q hlen hr hq hqr hncl _hun =>
    decPSibM_of_sibCol (r := r) (L := L) (q := q) hM hS I hlen hr hq hqr hncl hW,
    h.C2r⟩

/-- `seedVFResV3R20_of` with the sibling comparison of `M`. -/
theorem seedVFResV3R20_ofL {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (hW : SibColW M ρ) (h : SeedVFResV3R21 M ρ) : SeedVFResV3R20 M ρ :=
  ⟨seedPFResV3R18_ofL hM hS I hW h.pf, h.qnDomF, h.C2r⟩

/-- `seedVFResV3R8_of` with `CanonicalNeed` of `M.take x`. -/
theorem seedVFResV3R8_ofL {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hB : T2BelowAtV3U M ρ)
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hCanT : ∀ τ, Cons (M.take (M.length - 1)) τ → Good3 (M.take (M.length - 1)) τ →
      SibConsumer.CanonicalNeed (M.take (M.length - 1)) τ)
    (hC : T2VRASeedC M) (h : SeedVFResV3R9 M ρ) : SeedVFResV3R8 M ρ := by
  refine ⟨h.pf, h.qnDomF, fun r L q hlen hr hq hqr hncl hun => ?_, h.C2r⟩
  have hC1 := h.pf.C1 r L q hlen hr hq hqr hncl hun
  have hx : M.length - 1 = r + L := by omega
  have hBig : T2SeedCBig M ρ r L q :=
    t2SeedCBig_of_canonicalV3 hM hS I Ctx hlen hr hq hqr hncl hun hC1.decP (by rw [← hx]; exact hCanT)
  exact t2SeedCDomR_of hB hM hS I Ctx hz h2 hlen hr hq hqr hncl hun hC1 hBig hC

/-- `seedPFResV3R2_of` with `CanonicalNeed` of `M` and of `M.take x`. -/
theorem seedPFResV3R2_ofL {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hCanM : SibConsumer.CanonicalNeed M ρ)
    (hCanT : ∀ τ, Cons (M.take (M.length - 1)) τ → Good3 (M.take (M.length - 1)) τ →
      SibConsumer.CanonicalNeed (M.take (M.length - 1)) τ)
    (h : SeedPFResV3R3 M ρ) : SeedPFResV3R2 M ρ := by
  refine ⟨h.qr, h.sv, fun r L q hlen hr hq hqr Lc hLc => ⟨?_, (h.qn r L q hlen hr hq hqr Lc hLc).base⟩,
    fun r L q hlen hr hq hqr hncl hun => ⟨h.C1 r L q hlen hr hq hqr hncl hun, ?_⟩, h.C2r⟩
  · exact SibConsumer.qnUncRes_of_canonical hM hS I hlen hr hq hqr hLc hCanM
  · have hx : M.length - 1 = r + L := by omega
    exact t2SeedCBig_of_canonicalV3 hM hS I Ctx hlen hr hq hqr hncl hun
      (h.C1 r L q hlen hr hq hqr hncl hun).decP (by rw [← hx]; exact hCanT)

/-- `seedVFResV3R2_of` with `CanonicalNeed` of `M` and of `M.take x`. -/
theorem seedVFResV3R2_ofL {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hCanM : SibConsumer.CanonicalNeed M ρ)
    (hCanT : ∀ τ, Cons (M.take (M.length - 1)) τ → Good3 (M.take (M.length - 1)) τ →
      SibConsumer.CanonicalNeed (M.take (M.length - 1)) τ)
    (h : SeedVFResV3R3 M ρ) : SeedVFResV3R2 M ρ :=
  ⟨seedPFResV3R2_ofL hM hS I Ctx hCanM hCanT h.pf, h.qnDom, h.cDom, h.C2r⟩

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

include hF hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP in
/-- **The engine output of `t = 2` with the sibling comparison as a local input.** -/
theorem expOutV3S_2 : ExpOutV3S 2 := by
  intro M ρ rk C hW hpW hz h2 n hn
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hl : 2 ≤ M.length := by
    obtain ⟨r, hr⟩ := parLast_of C.S.e00 C.S.r01 C.S.r12 hz
    rw [h2] at hr
    have := par_lt M 2 _ r hr
    omega
  have I1 := C.pre (M.length - 1) (by omega) (by omega)
  -- the residuals that do not read the sibling comparison (global)
  have hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ) := fun M ρ rk C hz h2 =>
    c2Kids5_of6 C.std C.ne (coreW C.S C.I) hz h2 (hK6 M ρ rk C hz h2)
  have hK4 : T2AtV3 (fun M ρ => C2Kids4 M ρ) := fun M ρ rk C hz h2 =>
    c2Kids4_of5 C.std C.ne (coreW C.S C.I) hz h2 (hK5 M ρ rk C hz h2)
  have hK3 : T2AtV3 (fun M ρ => C2Kids3 M ρ) := fun M ρ rk C hz h2 =>
    c2Kids3_of4 C.std C.ne (coreW C.S C.I) hz h2 (hK4 M ρ rk C hz h2)
  have hK : T2AtV3 (fun M ρ => C2Kids M ρ) := fun M ρ rk C hz h2 =>
    c2Kids_of3 C.std C.ne (coreW C.S C.I) hz h2 (hK3 M ρ rk C hz h2)
  have hC2R : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFO.T2C2RootRel M ρ r L q) :=
    fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
      t2C2RootRel_of3 C.std C.ne (coreW C.S C.I) hz h2 hlen hr hq hqr hncl
        (t2C2RootRel3_of4 (hK4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)
          (hC2R4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu))
  have BXU : T2BelowAtV3U M ρ := t2BelowAtV3U_of C hz h2 (hBXU2 M ρ rk C hz h2)
  have FO := SeedFO.hFO_of_C2rel hC2R M ρ rk C hz h2
  have Kc := hK M ρ rk C hz h2
  -- the local sibling facts
  have hX := (sInvXJ_std C.std C.ne).1
  have hCanM : SibConsumer.CanonicalNeed M ρ := canonicalNeed_of_sibColW hX hW
  have hCanT : ∀ τ, Cons (M.take (M.length - 1)) τ → Good3 (M.take (M.length - 1)) τ →
      SibConsumer.CanonicalNeed (M.take (M.length - 1)) τ := by
    intro τ hτ _
    have hXT := (sInvXJ_std (std_take C.std (M.length - 1) (by omega)) (ne_SRO_of_rk I1.rank)).1
    exact SibConsumer.canonicalNeed_congr (agree_of_cons I1.cons hτ I1.rank)
      (canonicalNeed_of_sibColW hXT (hpW (M.length - 1) (by omega) (by omega)))
  -- the seed residual, down to its first form
  have VF21 := hVF21 M ρ rk C hz h2
  have VF20 := seedVFResV3R20_ofL C.std C.ne I hW VF21
  have VF19 := seedVFResV3R19_of C.std C.ne I C VF20
  have VF18 := seedVFResV3R18_of C.std C.ne I C VF19
  have VF17 := seedVFResV3R17_of C.std C.ne I C VF18
  have VF16 := seedVFResV3R16_of C.std C.ne I C VF17
  have VF15 := seedVFResV3R15_of C.std C.ne I C VF16
  have VF14 := seedVFResV3R14_of C.std C.ne I C VF15
  have VF13 := seedVFResV3R13_of C.std C.ne I VF14
  have VF12 := seedVFResV3R12_of C.std C.ne I VF13
  have VF11 := seedVFResV3R11_of C.std C.ne I C VF12
  have VF10 := seedVFResV3R10_of C.std C.ne I C VF11
  have VF9 := seedVFResV3R9_of C.std C.ne I C VF10
  have VF8 := seedVFResV3R8_ofL BXU C.std C.ne I C hz h2 hCanT (hSC M ρ rk C hz h2) VF9
  have VF7 := seedVFResV3R7_of I VF8 (hQNd M ρ rk C hz h2)
  have VF6 := seedVFResV3R6_of C.std C.ne I C VF7
  have VF5 := seedVFResV3R5_of C.std C.ne I C VF6
  have VF4 := seedVFResV3R4_of C.std C.ne I VF5
  have VF3 := seedVFResV3R3_of C.std C.ne I C VF4
  have VF2 := seedVFResV3R2_ofL C.std C.ne I C hCanM hCanT VF3
  have VFR := seedVFResV3R_of C.std C.ne I C VF2
  have VF0 : SeedVFResV3 M ρ := seedVFResV3_of C.std C.ne I hz h2 VFR Kc
  -- hSF, hSP
  have hPF := seed_frames_PFV3 C hz h2 VF0.pf
  have SF : T2SeedFrames G.QT2F M := fun r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl =>
    ⟨FO r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl, (hPF r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl).2⟩
  have SP : T2SeedFrames G.QT2P M := fun r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl =>
    ⟨FO r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl, (hPF r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl).1⟩
  -- hN
  have Pre : T2VRAPre M ρ := t2VRAPre_ofC BXU C.std C.ne I C hz h2
    (t2SeedPreShapeC_ofV3U BXU C.std C.ne I C hz h2 VF0.pf.C1 Kc)
  have Seed : T2VRASeed M := t2VRASeed_ofV3 BXU C.std C.ne I C hz h2 C.I.vra VF0.pf Pre
    (hQNd M ρ rk C hz h2) (hSC M ρ rk C hz h2)
    (fun r L q k hlen hr hq hqr hcl hu =>
      t2C2QKids_of_kids C.std C.ne I hz h2 hlen hr hq hqr (Kc r L q k hlen hr hq hqr hcl hu))
  have hS := seed_frames_VFV3 C hz h2 VF0
  have hVS : T2SeedFrames QVSF M :=
    fun r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl => (hS r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl).1
  have hFC : T2SeedFrames QFC M :=
    fun r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl => (hS r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl).2.2
  have Nn := t2_small_of_framesV3U4 C hz h2 BXU hVS hFC (hFD M ρ rk C hz h2) Seed Pre
    (hCopy M ρ rk C hz h2) (hVD M ρ rk C hz h2) (t2VRAK_KAG2_of_P (hAGP M ρ rk C hz h2))
  obtain ⟨σ, rkN, IN, _, hlt⟩ :=
    t2_carrierV3U hF BXU C.std C.ne C.I (C.drop hl) I1 hz h2 FO SF SP Nn n hn
  exact ⟨σ, rkN, IN, hlt⟩

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP in
/-- **`HSibColV3` from the other order residuals, step monotonicity at the pairs and the copy pairs.** -/
theorem hSibColV3_of_route (hMono : StepMonoSibV3) (hCopyU : SibCopyU4) : HSibColV3 :=
  hSibColV3_of_mono_copyU4' (hDropV3_of_inputs hDI) hF
    (expOutV3S_of 0 (expOutV3_of_core hF (expCore0_of_seedsU hAbsU hSeeds)))
    (expOutV3S_of 1 (expOut1_of_step_inputs hF hQR hQN))
    (expOutV3S_2 hF hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)
    hMono hCopyU

end

#print axioms expOutV3S_2
#print axioms hSibColV3_of_route

end Ytosk.ASib
