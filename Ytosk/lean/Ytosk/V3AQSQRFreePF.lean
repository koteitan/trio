/-
**The seed bundle `SeedPFResV3R4` without `QRNoSwitchD`, from the C2 frames of `r` alone (agent QS, 2026-11-15).**

`SeedPFResV3R4` is the field `pf` of `SeedVFResV3R5` (the level of `translation_order_res10`). Its field `qr`
(`QRRelR`) holds at every step (`qrRelR_holds`). Its other fields come from the chain
`SeedPFResV3R19 → … → SeedPFResV3R4`, which needs only `HSibColV2` and the field `C2r` (`SeedFr QPF`), and their
hypotheses exclude the case qr, where the field `qr` of `SeedPFResV3R19` (`QRNoSwitchD`) is vacuous.
This form does not mention the fields of the case qn (`T2SeedQNDomF`, `T2VRAQNDom`), so it stays usable when those
are restated.
-/
import Ytosk.V3AQSQRFree

namespace Ytosk.AQS
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G
set_option linter.unusedVariables false

/-- The chain `SeedPFResV3R19 → SeedPFResV3R4` of the files `V3SibMerge` … `V3QRW1`, composed. -/
theorem seedPFResV3R4_of_R19 (hSib : HSibColV2) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (Ctx : StepCtx3 M ρ rk) (h : SeedPFResV3R19 M ρ) : SeedPFResV3R4 M ρ := by
  have hM := Ctx.std
  have hS := Ctx.ne
  have I : Inv3W M ρ rk := coreW Ctx.S Ctx.I
  have h18 := seedPFResV3R18_of hSib hM hS I Ctx h
  have h17 := seedPFResV3R17_of hM hS I Ctx h18
  have h16 := seedPFResV3R16_of hM hS I Ctx h17
  have h15 := seedPFResV3R15_of hM hS I Ctx h16
  have h14 := seedPFResV3R14_of hM hS I Ctx h15
  have h13 := seedPFResV3R13_of hM hS I Ctx h14
  have h12 := seedPFResV3R12_of hM hS I Ctx h13
  have h11 := seedPFResV3R11_of hM hS I h12
  have h10 := seedPFResV3R10_of hM hS I h11
  have h9 := seedPFResV3R9_of hM hS I Ctx h10
  have h8 := seedPFResV3R8_of hM hS I Ctx h9
  have h7 := seedPFResV3R7_of hM hS I Ctx h8
  have h6 := seedPFResV3R6_of hM hS I Ctx h7
  exact seedPFResV3R4_of hM hS I Ctx h6

/-- **`SeedPFResV3R4` from the C2 frames of `r` (`SeedFr QPF`) and `HSibColV2`**, without `QRNoSwitchD`. -/
theorem seedPFResV3R4_of_C2r (hSib : HSibColV2) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (Ctx : StepCtx3 M ρ rk)
    (hC2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r) :
    SeedPFResV3R4 M ρ := by
  have hM := Ctx.std
  have hS := Ctx.ne
  have I : Inv3W M ρ rk := coreW Ctx.S Ctx.I
  have chain : (∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some r →
      (∀ i, upg M i ≠ some (r + L)) → False) → SeedPFResV3R4 M ρ := fun hvac =>
    seedPFResV3R4_of_R19 hSib Ctx ⟨fun r L hlen hr hq hXu _ _ => (hvac r L hlen hr hq hXu).elim, hC2r⟩
  have vacN : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (∀ r' L', r' + L' + 1 = M.length → par M 2 (r' + L') = some r' → par M 0 (r' + L') = some r' →
        (∀ i, upg M i ≠ some (r' + L')) → False) := by
    intro r L q hlen hr hq hqr r' L' hlen' hr' hq' _
    have e : r' + L' = r + L := by omega
    rw [e] at hr' hq'
    rw [hr] at hr'
    rw [hq] at hq'
    have h1 : r = r' := Option.some.inj hr'
    have h2' : q = r' := Option.some.inj hq'
    exact hqr (by omega)
  have vacS : ∀ r L, r + L + 1 = M.length → upg M (r + L - 1) = some (r + L) →
      (∀ r' L', r' + L' + 1 = M.length → par M 2 (r' + L') = some r' → par M 0 (r' + L') = some r' →
        (∀ i, upg M i ≠ some (r' + L')) → False) := by
    intro r L hlen hux r' L' hlen' _ _ hXu'
    have e : r' + L' = r + L := by omega
    rw [e] at hXu'
    exact hXu' _ hux
  refine ⟨fun r L hlen hr hq hXu Lc hLc => qrRelR_holds hM hS I Ctx hlen hr hq hXu hLc, ?_, ?_, hC2r⟩
  · intro r L hlen hr hq hux
    exact (chain (vacS r L hlen hux)).sv r L hlen hr hq hux
  · intro r L q hlen hr hq hqr hncl hun
    exact (chain (vacN r L q hlen hr hq hqr)).C1 r L q hlen hr hq hqr hncl hun

/-- **`SeedPFResV3R4` at every `t = 2` step** from `HSibColV3` and the C2 frames of `r`. -/
theorem hPF4_of_C2r (hSib3 : HSibColV3)
    (hC2r : T2AtV3 (fun M _ => ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k →
      SeedFr QPF M r L r)) :
    T2AtV3 (fun M ρ => SeedPFResV3R4 M ρ) :=
  fun M ρ rk C hz h2 => seedPFResV3R4_of_C2r (hSibColV2_of_3 hSib3) C (hC2r M ρ rk C hz h2)

#print axioms seedPFResV3R4_of_C2r
#print axioms hPF4_of_C2r

end Ytosk.AQS
