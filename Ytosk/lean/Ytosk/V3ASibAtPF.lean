/-
**The seed bundles at one step, from the sibling comparison at that step (agent Sib, 2026-11-16).**

The global `HSibColV3` enters the reductions of the other `t = 2` residuals only through the chain from
`SeedVFResV3R21` to `SeedPFResV3` / `SeedVFResV3` (`ACpF.chain_hPF`, `ACpF.chain_hVF`, `inv3V3_res30`).  Here the two
chains are stated at one step, with the sibling comparison of the step matrix `M` and of its proper prefixes in the
place of `HSibColV3`:

- `seedPF_at`: `SeedPFResV3 M ρ` from `SeedVFResV3R21 M ρ` and `C2Kids6 M ρ` (no `T2VRASeedC`);
- `seedVF_at`: `SeedVFResV3 M ρ`, with `T2BelowAtV3U2`, `T2VRASeedC` and `T2VRAQNDom` at the step in addition;
- `seedPF_S`, `seedVF_S`: the same in the form `T2AtV3S`.

With these a reduction that used `chain_hPF hSib3 …` at a step can be restated in the form `T2AtV3S` and placed
behind `hSibColV3_of_localS` without a cycle.
-/
import Ytosk.V3ASibAt2

namespace Ytosk.ASib
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false

/-- **`SeedPFResV3` at one step**, from the sibling comparison of `M` and of its proper prefixes. -/
theorem seedPF_at {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hW : SibColW M ρ) (hpW : ∀ j, 1 ≤ j → j < M.length → SibColW (M.take j) (drop1 M j rk))
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (aVF21 : SeedVFResV3R21 M ρ) (aK6 : C2Kids6 M ρ) : SeedPFResV3 M ρ := by
  have hM := C.std
  have hS := C.ne
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hl : 2 ≤ M.length := by
    obtain ⟨r, hr⟩ := parLast_of C.S.e00 C.S.r01 C.S.r12 hz
    rw [h2] at hr
    have := par_lt M 2 _ r hr
    omega
  have I1 := C.pre (M.length - 1) (by omega) (by omega)
  have Kc : C2Kids M ρ := c2Kids_of3 hM hS I hz h2 (c2Kids3_of4 hM hS I hz h2
    (c2Kids4_of5 hM hS I hz h2 (c2Kids5_of6 hM hS I hz h2 aK6)))
  have hX := (sInvXJ_std hM hS).1
  have hCanM : SibConsumer.CanonicalNeed M ρ := canonicalNeed_of_sibColW hX hW
  have hCanT : ∀ τ, Cons (M.take (M.length - 1)) τ → Good3 (M.take (M.length - 1)) τ →
      SibConsumer.CanonicalNeed (M.take (M.length - 1)) τ := by
    intro τ hτ _
    have hXT := (sInvXJ_std (std_take hM (M.length - 1) (by omega)) (ne_SRO_of_rk I1.rank)).1
    exact SibConsumer.canonicalNeed_congr (agree_of_cons I1.cons hτ I1.rank)
      (canonicalNeed_of_sibColW hXT (hpW (M.length - 1) (by omega) (by omega)))
  have p19 := aVF21.pf
  have p18 := seedPFResV3R18_ofL hM hS I hW p19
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
  have p2 := seedPFResV3R2_ofL hM hS I C hCanM hCanT p3
  have p1 := seedPFResV3R_of hM hS I C p2
  exact seedPFResV3_of hM hS I hz h2 p1 Kc

/-- **`SeedVFResV3` at one step**, from the sibling comparison of `M` and of its proper prefixes. -/
theorem seedVF_at {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hW : SibColW M ρ) (hpW : ∀ j, 1 ≤ j → j < M.length → SibColW (M.take j) (drop1 M j rk))
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (aBXU2 : T2BelowAtV3U2 M ρ) (aVF21 : SeedVFResV3R21 M ρ) (aK6 : C2Kids6 M ρ)
    (aQNd : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc)
    (aSC : T2VRASeedC M) : SeedVFResV3 M ρ := by
  have hM := C.std
  have hS := C.ne
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hl : 2 ≤ M.length := by
    obtain ⟨r, hr⟩ := parLast_of C.S.e00 C.S.r01 C.S.r12 hz
    rw [h2] at hr
    have := par_lt M 2 _ r hr
    omega
  have I1 := C.pre (M.length - 1) (by omega) (by omega)
  have Kc : C2Kids M ρ := c2Kids_of3 hM hS I hz h2 (c2Kids3_of4 hM hS I hz h2
    (c2Kids4_of5 hM hS I hz h2 (c2Kids5_of6 hM hS I hz h2 aK6)))
  have BXU : T2BelowAtV3U M ρ := t2BelowAtV3U_of C hz h2 aBXU2
  have hX := (sInvXJ_std hM hS).1
  have hCanM : SibConsumer.CanonicalNeed M ρ := canonicalNeed_of_sibColW hX hW
  have hCanT : ∀ τ, Cons (M.take (M.length - 1)) τ → Good3 (M.take (M.length - 1)) τ →
      SibConsumer.CanonicalNeed (M.take (M.length - 1)) τ := by
    intro τ hτ _
    have hXT := (sInvXJ_std (std_take hM (M.length - 1) (by omega)) (ne_SRO_of_rk I1.rank)).1
    exact SibConsumer.canonicalNeed_congr (agree_of_cons I1.cons hτ I1.rank)
      (canonicalNeed_of_sibColW hXT (hpW (M.length - 1) (by omega) (by omega)))
  have VF20 := seedVFResV3R20_ofL hM hS I hW aVF21
  have VF19 := seedVFResV3R19_of hM hS I C VF20
  have VF18 := seedVFResV3R18_of hM hS I C VF19
  have VF17 := seedVFResV3R17_of hM hS I C VF18
  have VF16 := seedVFResV3R16_of hM hS I C VF17
  have VF15 := seedVFResV3R15_of hM hS I C VF16
  have VF14 := seedVFResV3R14_of hM hS I C VF15
  have VF13 := seedVFResV3R13_of hM hS I VF14
  have VF12 := seedVFResV3R12_of hM hS I VF13
  have VF11 := seedVFResV3R11_of hM hS I C VF12
  have VF10 := seedVFResV3R10_of hM hS I C VF11
  have VF9 := seedVFResV3R9_of hM hS I C VF10
  have VF8 := seedVFResV3R8_ofL BXU hM hS I C hz h2 hCanT aSC VF9
  have VF7 := seedVFResV3R7_of I VF8 aQNd
  have VF6 := seedVFResV3R6_of hM hS I C VF7
  have VF5 := seedVFResV3R5_of hM hS I C VF6
  have VF4 := seedVFResV3R4_of hM hS I VF5
  have VF3 := seedVFResV3R3_of hM hS I C VF4
  have VF2 := seedVFResV3R2_ofL hM hS I C hCanM hCanT VF3
  have VFR := seedVFResV3R_of hM hS I C VF2
  exact seedVFResV3_of hM hS I hz h2 VFR Kc

/-- `SeedPFResV3` in the form `T2AtV3S`. -/
theorem seedPF_S (hVF21 : T2AtV3S (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3S (fun M ρ => C2Kids6 M ρ)) : T2AtV3S (fun M ρ => SeedPFResV3 M ρ) :=
  fun M ρ rk C hW hpW hz h2 => seedPF_at C hW hpW hz h2 (hVF21 M ρ rk C hW hpW hz h2)
    (hK6 M ρ rk C hW hpW hz h2)

/-- `SeedVFResV3` in the form `T2AtV3S`. -/
theorem seedVF_S (hBXU2 : T2AtV3S (fun M ρ => T2BelowAtV3U2 M ρ))
    (hVF21 : T2AtV3S (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3S (fun M ρ => C2Kids6 M ρ))
    (hQNd : T2AtV3S (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3S (fun M _ => T2VRASeedC M)) : T2AtV3S (fun M ρ => SeedVFResV3 M ρ) :=
  fun M ρ rk C hW hpW hz h2 => seedVF_at C hW hpW hz h2 (hBXU2 M ρ rk C hW hpW hz h2)
    (hVF21 M ρ rk C hW hpW hz h2) (hK6 M ρ rk C hW hpW hz h2) (hQNd M ρ rk C hW hpW hz h2)
    (hSC M ρ rk C hW hpW hz h2)

#print axioms seedPF_at
#print axioms seedVF_at
#print axioms seedPF_S
#print axioms seedVF_S

end Ytosk.ASib
