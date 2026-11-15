/-
**The sibling comparison from residuals asked only where the sibling comparison holds (agent Sib, 2026-11-16).**

`hSibColV3_of_others` takes the ten residuals of the `t = 2` engine as statements about every step (`T2AtV3 P`).
A reduction of one of them that itself takes the global `HSibColV3` (for instance `ACpF.hSC_res`, `ACpF.hCopy_res`)
cannot be composed with it: that would be a cycle.  Here the ten residuals are asked only at the steps where the
sibling comparison holds at the step matrix `M` and at its proper prefixes (`T2AtV3S P`), which is what the joint
induction has in hand at a step.

- `seedFO_at`, `expOut2_at`, `stepMono_t2_at`: the `t = 2` engine output and step monotonicity at one step, from the
  residual facts at that step (the proofs of `SeedFO.hFO_of_C2`, `expOutV3S_2`, `stepMonoV3_t2` with the facts at
  the step as hypotheses; the copies were made by a script).
- `expOutV3S_2L : ExpOutV3S 2` and `stepMonoV3S_L : StepMonoV3S` from the residuals in the form `T2AtV3S`.
- `inv3V3_sib_of_localS`, `hSibColV3_of_localS`: `Inv3V3 ∧ SibColW` at every standard matrix, and `HSibColV3`.
-/
import Ytosk.V3ASibEngines

namespace Ytosk.ASib
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
open T Classical WfExQ1 WfExQ2 G Ytosk.V3Main Ytosk.V3Main.SeedFO

/-- **The standard form of the states at the seed frames, at one step** (the proof of `SeedFO.hFO_of_C2`). -/
theorem seedFO_at {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hC2 : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k →
      T2C2RootRel M ρ r L q) : T2SeedFrames QFO M := by
  refine t2_seed_frames_of (Q := QFO) C.std C.ne (coreW C.S C.I) ?_ ?_ ?_ ?_
  · intro r L hlen hr hq hXu Lc hCL
    exact seedFO_qr C hz h2 hlen hr hq hXu hCL
  · intro r L hlen hr hq hux
    exact seedFO_sv C hz h2 hlen hr hq hux
  · intro r L q hlen hr hq hqr Lc hCL
    exact seedFO_qn C hz h2 hlen hr hq hqr hCL
  · intro r L q hlen hr hq hqr hncl i hi
    rcases hi with hi | hi <;> subst i
    · cases hu : upg M (r + L - 1) with
      | none =>
        exact seedFO_C C hz h2 hlen hr hq hqr hncl
          (cUnVq_of_un C hz h2 hlen hr hq hqr hu) r (Or.inl rfl)
      | some k => exact seedFO_C2_of C hlen hr (hC2 r L q k hlen hr hq hqr hncl hu)
    · exact seedFO_C_q C hz h2 hlen hr hq hqr

end

section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF

/-- **The engine output of `t = 2` at one step**, from the sibling comparison of `M` and of its proper prefixes and
the ten residual facts at this step. -/
theorem expOut2_at (hF : HFrameV3) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hW : SibColW M ρ) (hpW : ∀ j, 1 ≤ j → j < M.length → SibColW (M.take j) (drop1 M j rk))
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (aBXU2 : T2BelowAtV3U2 M ρ) (aVF21 : SeedVFResV3R21 M ρ) (aK6 : C2Kids6 M ρ)
    (aC2R4 : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q)
    (aFD : T2CopyK FDshAt M)
    (aQNd : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc)
    (aSC : T2VRASeedC M) (aCopy : T2VRACopyEsc2 M)
    (aVD : T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M) (aAGP : T2VRAK KAG2P M) :
    ∀ n, 2 ≤ n → ∃ σ rkN, Inv3V3 (expand M n) σ rkN ∧ root (expand M n) σ < root M ρ := by
  intro n hn
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hl : 2 ≤ M.length := by
    obtain ⟨r, hr⟩ := parLast_of C.S.e00 C.S.r01 C.S.r12 hz
    rw [h2] at hr
    have := par_lt M 2 _ r hr
    omega
  have I1 := C.pre (M.length - 1) (by omega) (by omega)
  -- the residuals that do not read the sibling comparison, at this step
  have K5 : C2Kids5 M ρ := c2Kids5_of6 C.std C.ne I hz h2 aK6
  have K4 : C2Kids4 M ρ := c2Kids4_of5 C.std C.ne I hz h2 K5
  have K3 : C2Kids3 M ρ := c2Kids3_of4 C.std C.ne I hz h2 K4
  have Kc : C2Kids M ρ := c2Kids_of3 C.std C.ne I hz h2 K3
  have BXU : T2BelowAtV3U M ρ := t2BelowAtV3U_of C hz h2 aBXU2
  have FO : T2SeedFrames QFO M := seedFO_at C hz h2 (fun r L q k hlen hr hq hqr hncl hu =>
    t2C2RootRel_of3 C.std C.ne I hz h2 hlen hr hq hqr hncl
      (t2C2RootRel3_of4 (K4 r L q k hlen hr hq hqr hncl hu) (aC2R4 r L q k hlen hr hq hqr hncl hu)))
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
  have VF21 := aVF21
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
  have VF8 := seedVFResV3R8_ofL BXU C.std C.ne I C hz h2 hCanT (aSC) VF9
  have VF7 := seedVFResV3R7_of I VF8 (aQNd)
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
    (aQNd) (aSC)
    (fun r L q k hlen hr hq hqr hcl hu =>
      t2C2QKids_of_kids C.std C.ne I hz h2 hlen hr hq hqr (Kc r L q k hlen hr hq hqr hcl hu))
  have hS := seed_frames_VFV3 C hz h2 VF0
  have hVS : T2SeedFrames QVSF M :=
    fun r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl => (hS r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl).1
  have hFC : T2SeedFrames QFC M :=
    fun r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl => (hS r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl).2.2
  have Nn := t2_small_of_framesV3U4 C hz h2 BXU hVS hFC (aFD) Seed Pre
    (aCopy) (aVD) (t2VRAK_KAG2_of_P (aAGP))
  obtain ⟨σ, rkN, IN, _, hlt⟩ :=
    t2_carrierV3U hF BXU C.std C.ne C.I (C.drop hl) I1 hz h2 FO SF SP Nn n hn
  exact ⟨σ, rkN, IN, hlt⟩

end

section
open T Classical Ytosk.WfAbsW Ytosk.WfT2X WfExQ1 WfExQ2 WfT2X WfAbsW
open Ytosk.V3Main Ytosk.V3Main.SeedPF

/-- **Step monotonicity of `v` at one step of type `t = 2`**, from `T2BelowAtV3U2` at this step. -/
theorem stepMono_t2_at {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (aBXU2 : T2BelowAtV3U2 M ρ) :
    ∀ n, 2 ≤ n → ∀ σ rkN, Inv3V3 (expand M n) σ rkN → ∀ i, i < M.length - 1 → σ.v i ≤ ρ.v i := by
  intro n hn σ rkN IN i hi
  have hM := C.std
  have hS := C.ne
  have IW : Inv3W M ρ rk := coreW C.S C.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hB : T2BelowAtV3U M ρ := t2BelowAtV3U_of C hz h2 aBXU2
  obtain ⟨r, hr⟩ := parLast_of hX.e00 hX.r01 hX.r12 hz
  rw [h2] at hr
  have hrx : r < M.length - 1 := par_lt M 2 _ r hr
  have hlen2 : 2 ≤ M.length := by omega
  have D := C.drop hlen2
  have hGall := good3_expand_t2V3 hM hS IW D hz h2 (t2BelowXE_V3U hB hM hS IW D hz h2)
    (t2CopyResV3 hM hS IW hz h2)
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  obtain ⟨L, hL⟩ : ∃ L, M.length - 1 = r + L := ⟨M.length - 1 - r, by omega⟩
  have hlen : r + L + 1 = M.length := by omega
  rw [hL] at hr
  have hexp : ∀ m, expand M m = TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m := by
    intro m
    have h := expand_eq_gexp M m hlen2 hzT (by rw [h2]; rw [hL]; exact hr)
    rw [h2, hL] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  have hCN := IN.cons
  have hGN := IN.good
  have key := t2_monoV3U hB hM hS IW D hz h2 hlen hr n hn
    (fun m hm1 _ τ hτ => by rw [← hexp m] at hτ ⊢; exact hGall m hm1 τ hτ) σ
    (by rw [← hexp n]; exact hCN)
    (fun j _ hj => by rw [← hexp n] at hj; exact ⟨hGN.ot_o j hj, hGN.ot_v j hj⟩)
    (by rw [← hexp n]; exact hGN)
  exact key i (by omega)

end

section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF

/-- **A statement about the step matrix, asked at the steps of type `t = 2` where the sibling comparison holds** at
the step matrix and at its proper prefixes. -/
def T2AtV3S (P : Mat → Valn → Prop) : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → SibColW M ρ →
    (∀ j, 1 ≤ j → j < M.length → SibColW (M.take j) (drop1 M j rk)) →
    col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) = 2 → P M ρ

theorem t2AtV3S_of {P : Mat → Valn → Prop} (h : T2AtV3 P) : T2AtV3S P :=
  fun M ρ rk C _ _ hz h2 => h M ρ rk C hz h2

/-- **The engine output of `t = 2`** from the ten residuals in the form `T2AtV3S`. -/
theorem expOutV3S_2L (hF : HFrameV3)
    (hBXU2 : T2AtV3S (fun M ρ => T2BelowAtV3U2 M ρ))
    (hVF21 : T2AtV3S (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3S (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3S (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3S (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3S (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3S (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3S (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3S (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3S (fun M _ => T2VRAK KAG2P M)) : ExpOutV3S 2 :=
  fun M ρ rk C hW hpW hz h2 => expOut2_at hF C hW hpW hz h2
    (hBXU2 M ρ rk C hW hpW hz h2) (hVF21 M ρ rk C hW hpW hz h2) (hK6 M ρ rk C hW hpW hz h2)
    (hC2R4 M ρ rk C hW hpW hz h2) (hFD M ρ rk C hW hpW hz h2) (hQNd M ρ rk C hW hpW hz h2)
    (hSC M ρ rk C hW hpW hz h2) (hCopy M ρ rk C hW hpW hz h2) (hVD M ρ rk C hW hpW hz h2)
    (hAGP M ρ rk C hW hpW hz h2)

/-- **Step monotonicity of `v`** with the residual of `t = 2` in the form `T2AtV3S`. -/
theorem stepMonoV3S_L (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : Ytosk.V3Main.HQRInputsStepV3) (hQN : Ytosk.V3Main.HQNInputsV3)
    (hBXU2 : T2AtV3S (fun M ρ => T2BelowAtV3U2 M ρ)) : StepMonoV3S := by
  intro M ρ rk C hW hpW hz n hn σ rkN IN i hi
  have hs : TRIO.srow M (M.length - 1) = 0 ∨ TRIO.srow M (M.length - 1) = 1 ∨
      TRIO.srow M (M.length - 1) = 2 := by
    unfold TRIO.srow; split_ifs <;> simp
  rcases hs with h0 | h1 | h2
  · exact stepMonoV3_t0 hAbsU hSeeds M ρ rk C hz h0 n hn σ rkN IN i hi
  · exact stepMonoV3_t1 hF hQR hQN M ρ rk C hz h1 n hn σ rkN IN i hi
  · exact stepMono_t2_at C hz h2 (hBXU2 M ρ rk C hW hpW hz h2) n hn σ rkN IN i hi

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : Ytosk.V3Main.HQRInputsStepV3) (hQN : Ytosk.V3Main.HQNInputsV3)
    (hBXU2 : T2AtV3S (fun M ρ => T2BelowAtV3U2 M ρ))
    (hVF21 : T2AtV3S (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3S (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3S (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3S (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3S (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3S (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3S (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3S (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3S (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP in
/-- **`Inv3V3 ∧ SibColW` at every standard matrix**, with the ten residuals of `t = 2` asked only where the sibling
comparison holds. -/
theorem inv3V3_sib_of_localS :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk ∧ SibColW M ρ :=
  inv3V3_sib_of_engines (hDropV3_of_inputs hDI) hF
    (expOutV3S_of 0 (expOutV3_of_core hF (expCore0_of_seedsU hAbsU hSeeds)))
    (expOutV3S_of 1 (expOut1_of_step_inputs hF hQR hQN))
    (expOutV3S_2L hF hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)
    (stepMonoV3S_L hF hAbsU hSeeds hQR hQN hBXU2)

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP in
/-- **`HSibColV3`**, with the ten residuals of `t = 2` asked only where the sibling comparison holds. -/
theorem hSibColV3_of_localS : HSibColV3 :=
  hSibColV3_of_engines (hDropV3_of_inputs hDI) hF
    (expOutV3S_of 0 (expOutV3_of_core hF (expCore0_of_seedsU hAbsU hSeeds)))
    (expOutV3S_of 1 (expOut1_of_step_inputs hF hQR hQN))
    (expOutV3S_2L hF hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)
    (stepMonoV3S_L hF hAbsU hSeeds hQR hQN hBXU2)

end

end

#print axioms seedFO_at
#print axioms expOut2_at
#print axioms stepMono_t2_at
#print axioms expOutV3S_2L
#print axioms stepMonoV3S_L
#print axioms inv3V3_sib_of_localS
#print axioms hSibColV3_of_localS

end Ytosk.ASib
