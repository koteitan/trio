import Ytosk.V3QNSeedFramesW

/-! Remove qn domination from the seed bundle. The private intermediate bundles
and bridges follow the existing residual conversions; their other fields are
unchanged. At the seed consumer only the proved own-level bound is used. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

-- Repaired bundle/conversion from V3SibMerge.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


/-- The current seed bundle with the obsolete qn domination field removed. -/
structure SeedVFResV3R22 (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R19 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3DecPSibM.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R20_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R18 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3SibMerge.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R20_of_qnw (hSib : HSibColV2) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R22 M ρ) : SeedVFResV3R20_qnw M ρ :=
  ⟨seedPFResV3R18_of hSib hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3QRNoSwitchD.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R19_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R17 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3DecPSibM.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R19_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R20_qnw M ρ) : SeedVFResV3R19_qnw M ρ :=
  ⟨seedPFResV3R17_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3DecPUntopB.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R18_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R16 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3QRNoSwitchD.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R18_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R19_qnw M ρ) : SeedVFResV3R18_qnw M ρ :=
  ⟨seedPFResV3R16_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3DecPUntopA.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R17_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R15 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3DecPUntopB.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R17_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R18_qnw M ρ) : SeedVFResV3R17_qnw M ρ :=
  ⟨seedPFResV3R15_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3QRNoSwitchC.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R16_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R14 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3DecPUntopA.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R16_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R17_qnw M ρ) : SeedVFResV3R16_qnw M ρ :=
  ⟨seedPFResV3R14_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3QRNoSwitchB.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R15_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R13 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3QRNoSwitchC.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R15_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R16_qnw M ρ) : SeedVFResV3R15_qnw M ρ :=
  ⟨seedPFResV3R13_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3DecPColEq.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R14_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R12 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3QRNoSwitchB.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R14_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R15_qnw M ρ) : SeedVFResV3R14_qnw M ρ :=
  ⟨seedPFResV3R12_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3DecPTopWire2.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R13_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R11 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3DecPColEq.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R13_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (h : SeedVFResV3R14_qnw M ρ) : SeedVFResV3R13_qnw M ρ :=
  ⟨seedPFResV3R11_of hM hS I h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3DecPTopWire.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R12_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R10 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3DecPTopWire2.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R12_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (h : SeedVFResV3R13_qnw M ρ) : SeedVFResV3R12_qnw M ρ :=
  ⟨seedPFResV3R10_of hM hS I h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3C1Strict.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R11_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R9 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3DecPTopWire.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R11_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R12_qnw M ρ) : SeedVFResV3R11_qnw M ρ :=
  ⟨seedPFResV3R9_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3SVStrictTop.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R10_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R8 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3C1Strict.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R10_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R11_qnw M ρ) : SeedVFResV3R10_qnw M ρ :=
  ⟨seedPFResV3R8_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3CDomVRA.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R9_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R7 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3SVStrictTop.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R9_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R10_qnw M ρ) : SeedVFResV3R9_qnw M ρ :=
  ⟨seedPFResV3R7_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3QNDomF.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R8_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R7 M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDomR M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3CDomVRA.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R8_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hB : T2BelowAtV3U M ρ)
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hCan : HCanon) (hC : T2VRASeedC M) (h : SeedVFResV3R9_qnw M ρ) : SeedVFResV3R8_qnw M ρ := by
  refine ⟨h.pf, fun r L q hlen hr hq hqr hncl hun => ?_, h.C2r⟩
  have hC1 := h.pf.C1 r L q hlen hr hq hqr hncl hun
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hcnt := counted_take_last (M := M) (by omega) I.r0p I.z2 I.sd I.z1 I.uat
  have hRk1 : Rk (M.take (M.length - 1)) rk := rk_take (by omega) I.rank hcnt
  rw [show M.length - 1 = r + L by omega] at hRk1
  have hTS : M.take (r + L) ≠ SRO := ne_SRO_of_rk hRk1
  have hTstd : Std (M.take (r + L)) := std_take hM (r + L) (by omega)
  have hBig : T2SeedCBig M ρ r L q := t2SeedCBig_of_canonicalV3 hM hS I Ctx hlen hr hq hqr hncl hun hC1.decP
    (fun τ hτ hG => hCan _ τ rk hTstd hTS hτ hRk1 hG)
  exact t2SeedCDomR_of hB hM hS I Ctx hz h2 hlen hr hq hqr hncl hun hC1 hBig hC
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3RwFree.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R7_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R7 M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDomR M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3AQNSeedN.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R7_ofN_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (I : Inv3W M ρ rk) (h : SeedVFResV3R8_qnw M ρ)
    (hQN : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc) : SeedVFResV3R7_qnw M ρ :=
  ⟨h.pf, h.cDom, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3QRW1.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R6_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R6 M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDomR M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3RwFree.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R6_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R7_qnw M ρ) : SeedVFResV3R6_qnw M ρ :=
  ⟨seedPFResV3R6_of hM hS I Ctx h.pf, h.cDom, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3CDomR.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R5_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R4 M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDomR M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3QRW1.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R5_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R6_qnw M ρ) : SeedVFResV3R5_qnw M ρ :=
  ⟨seedPFResV3R4_of hM hS I Ctx h.pf, h.cDom, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3QNBase.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R4_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R4 M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDom M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3CDomR.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R4_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (h : SeedVFResV3R5_qnw M ρ) : SeedVFResV3R4_qnw M ρ :=
  ⟨h.pf, fun r L q hlen hr hq hqr hncl hu =>
    t2SeedCDom_ofR hM hS I hlen hr hq hqr (h.cDom r L q hlen hr hq hqr hncl hu), h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3SeedCanon.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R3_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R3 M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDom M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3QNBase.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R3_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R4_qnw M ρ) : SeedVFResV3R3_qnw M ρ :=
  ⟨seedPFResV3R3_of hM hS I Ctx h.pf, h.cDom, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3SeedPFNarrow.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R2_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R2 M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDom M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3SeedCanon.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R2_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (hCan : HCanon)
    (h : SeedVFResV3R3_qnw M ρ) : SeedVFResV3R2_qnw M ρ :=
  ⟨seedPFResV3R2_of hM hS I Ctx hCan h.pf, h.cDom, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3C2QKids.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDom M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3SeedPFNarrow.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R2_qnw M ρ) :
    SeedVFResV3R_qnw M ρ :=
  ⟨seedPFResV3R_of hM hS I Ctx h.pf, h.cDom, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3SeedVFAll.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3_qnw (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3 M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDom M ρ r L q
  C2 : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → ∀ i, (i = r ∨ i = q) → SeedFr QVF M r L i
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3C2QKids.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3_of_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (h : SeedVFResV3R_qnw M ρ) (hK : C2Kids M ρ) : SeedVFResV3_qnw M ρ :=
  ⟨seedPFResV3_of hM hS I hz h2 h.pf hK, h.cDom, fun r L q k hlen hr hq hqr hcl hu i hi => by
    rcases hi with rfl | rfl
    · exact h.C2r _ L q k hlen hr hq hqr hcl hu
    · exact seedFr_q_C2 hM hS I hz h2 hlen hr hq hqr (hK r L _ k hlen hr hq hqr hcl hu)⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3SeedVFAll.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seed_frames_VFV3_qnw {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hRes : SeedVFResV3_qnw M ρ) : T2SeedFrames QVF M := by
  have hM := Ctx.std
  have hS := Ctx.ne
  have I : Inv3W M ρ rk := coreW Ctx.S Ctx.I
  refine t2_seed_frames_of (Q := QVF) hM hS I ?_ ?_ ?_ ?_
  · intro r L hlen hr hq hXu Lc hLc
    have J := Ctx.pre (r + L) (by have := par_lt M 2 _ r hr; omega) (by omega)
    have h := seed_frames_qr3V3 hM hS I Ctx hz h2 hlen hr hq hXu hLc (hRes.pf.qr r L hlen hr hq hXu Lc hLc)
      J.cons ⟨rk, J.rank⟩
    exact seedFr_and h.1 h.2.2
  · intro r L hlen hr hq hux
    have J := Ctx.pre (r + L) (by have := par_lt M 2 _ r hr; omega) (by omega)
    have hFix := t2SeedSVFix_holdsV3 hM hS I Ctx hlen hr hq hux
    have h := seed_frames_sv3V3 hM hS I Ctx hz h2 hlen hr hq hux (hRes.pf.sv r L hlen hr hq hux) hFix
      J.cons J.rank J.vs J.fo J.fc
    exact seedFr_and h.1 h.2.2
  · intro r L q hlen hr hq hqr Lc hLc i hi
    have J := Ctx.pre (r + L) (by have := par_lt M 2 _ r hr; omega) (by omega)
    have h := seed_frames_qn3V3W hM hS I Ctx hz h2 hlen hr hq hqr hLc (hRes.pf.qn r L q hlen hr hq hqr Lc hLc)
      (t2SeedQNDomV_holds hM hS I hlen hr hq hqr hLc) J.cons ⟨rk, J.rank⟩ i hi
    exact seedFr_and h.1 h.2.2
  · intro r L q hlen hr hq hqr hncl i hi
    cases hu : upg M (r + L - 1) with
    | none =>
      have J := Ctx.pre (r + L) (by have := par_lt M 2 _ r hr; omega) (by omega)
      obtain ⟨hCR, hBig⟩ := hRes.pf.C1 r L q hlen hr hq hqr hncl hu
      have hFix := t2SeedCFix_ofV3 hM hS I Ctx hlen hr hq hqr hncl hCR hBig
      have h := seed_frames_C3V3 hM hS I Ctx hz h2 hlen hr hq hqr hncl hCR hFix
        (hRes.cDom r L q hlen hr hq hqr hncl hu) J.cons J.rank J.vs J.fo J.fc i hi
      exact seedFr_and h.1 h.2.2
    | some k => exact hRes.C2 r L q k hlen hr hq hqr hncl hu i hi
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3T2SmallV3U3.lean
namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfT2X WfAbsW G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open Classical G


private theorem hN_of4_qnw (hBXU : T2AtV3 T2BelowAtV3U) (hVF : T2AtV3 (fun M ρ => SeedVFResV3_qnw M ρ))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M)) (hSeed : T2AtV3 (fun M _ => T2VRASeed M))
    (hPre : T2AtV3 (fun M ρ => T2VRAPre M ρ)) (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M)) (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M)) :
    T2SmallV3 := by
  intro M ρ rk C hz h2
  have hS := seed_frames_VFV3_qnw C hz h2 (hVF M ρ rk C hz h2)
  have hVS : T2SeedFrames QVSF M :=
    fun r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl => (hS r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl).1
  have hFC : T2SeedFrames QFC M :=
    fun r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl => (hS r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl).2.2
  exact t2_small_of_framesV3U4 C hz h2 (hBXU M ρ rk C hz h2) hVS hFC (hFD M ρ rk C hz h2)
    (hSeed M ρ rk C hz h2) (hPre M ρ rk C hz h2) (hCopy M ρ rk C hz h2) (hVD M ρ rk C hz h2) (hAG M ρ rk C hz h2)
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem hN_of5_qnn_qnw (hBXU : T2AtV3 T2BelowAtV3U) (hVF : T2AtV3 (fun M ρ => SeedVFResV3_qnw M ρ))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hK : T2AtV3 (fun M ρ => ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k →
      T2C2Kids M ρ r L q))
    (hQN : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M)) :
    T2SmallV3 := by
  have hPre : T2AtV3 (fun M ρ => T2VRAPre M ρ) := hPre_of hBXU (fun M ρ rk C hz h2 => (hVF M ρ rk C hz h2).pf) hK
  have hSeed : T2AtV3 (fun M _ => T2VRASeed M) := by
    intro M ρ rk C hz h2
    have I : Inv3W M ρ rk := coreW C.S C.I
    exact t2VRASeed_ofV3N (hBXU M ρ rk C hz h2) C.std C.ne I C hz h2 C.I.vra (hVF M ρ rk C hz h2).pf
      (hPre M ρ rk C hz h2) (hQN M ρ rk C hz h2) (hC M ρ rk C hz h2)
      (fun r L q k hlen hr hq hqr hcl hu =>
        t2C2QKids_of_kids C.std C.ne I hz h2 hlen hr hq hqr (hK M ρ rk C hz h2 r L q k hlen hr hq hqr hcl hu))
  exact hN_of4_qnw hBXU hVF hFD hSeed hPre hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem hN_of6_qnn_qnw (hBXU : T2AtV3 T2BelowAtV3U) (hVF : T2AtV3 (fun M ρ => SeedVFResV3R_qnw M ρ))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hK : T2AtV3 (fun M ρ => C2Kids M ρ))
    (hQN : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M)) :
    T2SmallV3 :=
  hN_of5_qnn_qnw hBXU (fun M ρ rk C hz h2 => seedVFResV3_of_qnw C.std C.ne (coreW C.S C.I) hz h2 (hVF M ρ rk C hz h2)
    (hK M ρ rk C hz h2)) hFD hK hQN hC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem hN_of7_qnn_qnw (hBXU : T2AtV3 T2BelowAtV3U) (hVF : T2AtV3 (fun M ρ => SeedVFResV3R2_qnw M ρ))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hK : T2AtV3 (fun M ρ => C2Kids M ρ))
    (hQN : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M)) :
    T2SmallV3 :=
  hN_of6_qnn_qnw hBXU (fun M ρ rk C hz h2 => seedVFResV3R_of_qnw C.std C.ne (coreW C.S C.I) C (hVF M ρ rk C hz h2))
    hFD hK hQN hC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem hN_of8_qnn_qnw (hCan : HCanon) (hBXU : T2AtV3 T2BelowAtV3U) (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hK : T2AtV3 (fun M ρ => C2Kids M ρ))
    (hQN : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M)) :
    T2SmallV3 :=
  hN_of7_qnn_qnw hBXU (fun M ρ rk C hz h2 => seedVFResV3R2_of_qnw C.std C.ne (coreW C.S C.I) C hCan (hVF M ρ rk C hz h2))
    hFD hK hQN hC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU : T2AtV3 T2BelowAtV3U)
    (hCan : HCanon)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hK : T2AtV3 (fun M ρ => C2Kids M ρ))
    (hC2R : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFO.T2C2RootRel M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU hCan hVF hK hC2R hFD hQNd hSC hCopy hVD hAG


private theorem desc3_res_qnn_qnw : Desc3 :=
  desc3_of_step_enginesV3UU (hDropV3_of_inputs hDI) hF hAbsU hSeeds hQR hQN hBXU
    (SeedFO.hFO_of_C2rel hC2R)
    (hSF_of4 hCan (fun M ρ rk C hz h2 => (hVF M ρ rk C hz h2).pf) hK hC2R)
    (hSP_of4 hCan (fun M ρ rk C hz h2 => (hVF M ρ rk C hz h2).pf) hK hC2R)
    (hN_of8_qnn_qnw hCan hBXU hVF hFD hK hQNd hSC hCopy hVD hAG)
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU : T2AtV3 T2BelowAtV3U)
    (hCan : HCanon)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hK3 : T2AtV3 (fun M ρ => C2Kids3 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU hCan hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem desc3_res2_qnn_qnw : Desc3 :=
  desc3_res_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU hCan hVF
    (fun M ρ rk C hz h2 => c2Kids_of3 C.std C.ne (coreW C.S C.I) hz h2 (hK3 M ρ rk C hz h2))
    (fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu => t2C2RootRel_of3 C.std C.ne (coreW C.S C.I) hz h2
      hlen hr hq hqr hncl (hC2R3 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu))
    hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCan : HCanon)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hK3 : T2AtV3 (fun M ρ => C2Kids3 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCan hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem desc3_res3_qnn_qnw : Desc3 :=
  desc3_res2_qnn_qnw hDI hF hAbsU hSeeds hQR hQN (fun M ρ rk C hz h2 => t2BelowAtV3U_of C hz h2 (hBXU2 M ρ rk C hz h2))
    hCan hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCan : HCanon)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hK3 : T2AtV3 (fun M ρ => C2Kids3 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCan hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res3_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  order_pres (desc3_res3_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCan hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG)
    hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH : HCanonHard)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hK3 : T2AtV3 (fun M ρ => C2Kids3 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res4_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res3_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 (hCanon_of_hard hCanH) hVF hK3 hC2R3 hFD hQNd hSC
    hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH : HCanonHard)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hK4 : T2AtV3 (fun M ρ => C2Kids4 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH hVF hK4 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res5_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res4_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH hVF
    (fun M ρ rk C hz h2 => c2Kids3_of4 C.std C.ne (coreW C.S C.I) hz h2 (hK4 M ρ rk C hz h2))
    hC2R3 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hK4 : T2AtV3 (fun M ρ => C2Kids4 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF hK4 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res6_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res5_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 (hCanonHard_of_2 hCanH2) hVF hK4 hC2R3 hFD hQNd hSC
    hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hK4 : T2AtV3 (fun M ρ => C2Kids4 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF hK4 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res7_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res6_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF hK4
    (fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu => t2C2RootRel3_of4
      (hK4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu) (hC2R4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu))
    hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res8_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res7_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF
    (fun M ρ rk C hz h2 => c2Kids4_of5 C.std C.ne (coreW C.S C.I) hz h2 (hK5 M ρ rk C hz h2))
    hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF4 : T2AtV3 (fun M ρ => SeedVFResV3R4_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF4 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res9_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res8_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R3_of_qnw C.std C.ne (coreW C.S C.I) C (hVF4 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF5 : T2AtV3 (fun M ρ => SeedVFResV3R5_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF5 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res10_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res9_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R4_of_qnw C.std C.ne (coreW C.S C.I) (hVF5 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF6 : T2AtV3 (fun M ρ => SeedVFResV3R6_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF6 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res11_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res10_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R5_of_qnw C.std C.ne (coreW C.S C.I) C (hVF6 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF7 : T2AtV3 (fun M ρ => SeedVFResV3R7_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF7 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res12_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res11_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R6_of_qnw C.std C.ne (coreW C.S C.I) C (hVF7 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF8 : T2AtV3 (fun M ρ => SeedVFResV3R8_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF8 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res13_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res12_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R7_ofN_qnw (coreW C.S C.I) (hVF8 M ρ rk C hz h2) (hQNd M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF9 : T2AtV3 (fun M ρ => SeedVFResV3R9_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF9 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res14_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res13_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R8_of_qnw (t2BelowAtV3U_of C hz h2 (hBXU2 M ρ rk C hz h2)) C.std C.ne
      (coreW C.S C.I) C hz h2 (hCanon_of_hard (hCanonHard_of_2 hCanH2)) (hSC M ρ rk C hz h2) (hVF9 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF10 : T2AtV3 (fun M ρ => SeedVFResV3R10_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF10 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res15_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res14_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R9_of_qnw C.std C.ne (coreW C.S C.I) C (hVF10 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF11 : T2AtV3 (fun M ρ => SeedVFResV3R11_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF11 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res16_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res15_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R10_of_qnw C.std C.ne (coreW C.S C.I) C (hVF11 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF12 : T2AtV3 (fun M ρ => SeedVFResV3R12_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF12 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res17_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res16_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R11_of_qnw C.std C.ne (coreW C.S C.I) C (hVF12 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF13 : T2AtV3 (fun M ρ => SeedVFResV3R13_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF13 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res18_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res17_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R12_of_qnw C.std C.ne (coreW C.S C.I) (hVF13 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF14 : T2AtV3 (fun M ρ => SeedVFResV3R14_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF14 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res19_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res18_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R13_of_qnw C.std C.ne (coreW C.S C.I) (hVF14 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF15 : T2AtV3 (fun M ρ => SeedVFResV3R15_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF15 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res20_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res19_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R14_of_qnw C.std C.ne (coreW C.S C.I) C (hVF15 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF16 : T2AtV3 (fun M ρ => SeedVFResV3R16_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF16 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res21_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res20_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R15_of_qnw C.std C.ne (coreW C.S C.I) C (hVF16 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF17 : T2AtV3 (fun M ρ => SeedVFResV3R17_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF17 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res22_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res21_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R16_of_qnw C.std C.ne (coreW C.S C.I) C (hVF17 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH3 : HCanonHard3)
    (hVF17 : T2AtV3 (fun M ρ => SeedVFResV3R17_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3 hVF17 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res23_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res22_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 (hCanonHard2_of_3 hCanH3)
    hVF17
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH3 : HCanonHard3)
    (hVF18 : T2AtV3 (fun M ρ => SeedVFResV3R18_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3 hVF18 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res24_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res23_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3
    (fun M ρ rk C hz h2 => seedVFResV3R17_of_qnw C.std C.ne (coreW C.S C.I) C (hVF18 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH3 : HCanonHard3)
    (hVF19 : T2AtV3 (fun M ρ => SeedVFResV3R19_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3 hVF19 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res25_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res24_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3
    (fun M ρ rk C hz h2 => seedVFResV3R18_of_qnw C.std C.ne (coreW C.S C.I) C (hVF19 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH3 : HCanonHard3)
    (hVF20 : T2AtV3 (fun M ρ => SeedVFResV3R20_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3 hVF20 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res26_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res25_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3
    (fun M ρ rk C hz h2 => seedVFResV3R19_of_qnw C.std C.ne (coreW C.S C.I) C (hVF20 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib : HSibColV2)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib hVF21 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res27_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res26_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 (hCanonHard3_of_sibCol hSib)
    (fun M ρ rk C hz h2 => seedVFResV3R20_of_qnw hSib C.std C.ne (coreW C.S C.I) C (hVF21 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res28_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res27_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 (hSibColV2_of_3 hSib3)
    hVF21
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res29_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res28_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hVF21
    (fun M ρ rk C hz h2 => c2Kids5_of6 C.std C.ne (coreW C.S C.I) hz h2 (hK6 M ρ rk C hz h2))
    hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP


private theorem translation_order_res30_qnn_qnw
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res29_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hVF21
    hK6
    hC2R4 hFD hQNd hSC hCopy hVD
    (fun M ρ rk C hz h2 => t2VRAK_KAG2_of_P (hAGP M ρ rk C hz h2)) hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hSC hCopy hVD hAGP


/-- Order preservation without the qnDomF residual. -/
theorem translation_order_res32
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res30_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD (fun M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL =>
      Ytosk.AQN.t2VRAQNDomN_holds C.std C.ne (coreW C.S C.I) hlen hr hq hqr hCL) hSC hCopy hVD hAGP
    hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hD : HDropV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU : T2AtV3 T2BelowAtV3U)
    (hFO : T2AtV3 (fun M _ => T2SeedFrames QFO M))
    (hSF : T2AtV3 (fun M _ => T2SeedFrames G.QT2F M))
    (hSP : T2AtV3 (fun M _ => T2SeedFrames G.QT2P M))
    (hN : T2SmallV3)

include hD hF hAbsU hSeeds hQR hQN hBXU hFO hSF hSP hN


private theorem inv3V3_step_engines_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_all hD hF (expOutV3_of_core hF (expCore0_of_seedsU hAbsU hSeeds))
    (expOut1_of_step_inputs hF hQR hQN) (expOut2_of_inputsU hF hBXU hFO hSF hSP hN)
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU : T2AtV3 T2BelowAtV3U)
    (hCan : HCanon)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hK : T2AtV3 (fun M ρ => C2Kids M ρ))
    (hC2R : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFO.T2C2RootRel M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU hCan hVF hK hC2R hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_step_engines_qnn_qnw (hDropV3_of_inputs hDI) hF hAbsU hSeeds hQR hQN hBXU
    (SeedFO.hFO_of_C2rel hC2R)
    (hSF_of4 hCan (fun M ρ rk C hz h2 => (hVF M ρ rk C hz h2).pf) hK hC2R)
    (hSP_of4 hCan (fun M ρ rk C hz h2 => (hVF M ρ rk C hz h2).pf) hK hC2R)
    (hN_of8_qnn_qnw hCan hBXU hVF hFD hK hQNd hSC hCopy hVD hAG)
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU : T2AtV3 T2BelowAtV3U)
    (hCan : HCanon)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hK3 : T2AtV3 (fun M ρ => C2Kids3 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU hCan hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res2_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU hCan hVF
    (fun M ρ rk C hz h2 => c2Kids_of3 C.std C.ne (coreW C.S C.I) hz h2 (hK3 M ρ rk C hz h2))
    (fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu => t2C2RootRel_of3 C.std C.ne (coreW C.S C.I) hz h2
      hlen hr hq hqr hncl (hC2R3 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu))
    hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCan : HCanon)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hK3 : T2AtV3 (fun M ρ => C2Kids3 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCan hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res3_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res2_qnn_qnw hDI hF hAbsU hSeeds hQR hQN (fun M ρ rk C hz h2 => t2BelowAtV3U_of C hz h2 (hBXU2 M ρ rk C hz h2))
    hCan hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH : HCanonHard)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hK3 : T2AtV3 (fun M ρ => C2Kids3 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res4_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res3_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 (hCanon_of_hard hCanH) hVF hK3 hC2R3 hFD hQNd hSC
    hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH : HCanonHard)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hK4 : T2AtV3 (fun M ρ => C2Kids4 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH hVF hK4 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res5_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res4_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH hVF
    (fun M ρ rk C hz h2 => c2Kids3_of4 C.std C.ne (coreW C.S C.I) hz h2 (hK4 M ρ rk C hz h2))
    hC2R3 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hK4 : T2AtV3 (fun M ρ => C2Kids4 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF hK4 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res6_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res5_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 (hCanonHard_of_2 hCanH2) hVF hK4 hC2R3 hFD hQNd hSC
    hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hK4 : T2AtV3 (fun M ρ => C2Kids4 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF hK4 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res7_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res6_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF hK4
    (fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu => t2C2RootRel3_of4
      (hK4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu) (hC2R4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu))
    hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res8_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res7_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF
    (fun M ρ rk C hz h2 => c2Kids4_of5 C.std C.ne (coreW C.S C.I) hz h2 (hK5 M ρ rk C hz h2))
    hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF4 : T2AtV3 (fun M ρ => SeedVFResV3R4_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF4 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res9_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res8_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R3_of_qnw C.std C.ne (coreW C.S C.I) C (hVF4 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF5 : T2AtV3 (fun M ρ => SeedVFResV3R5_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF5 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res10_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res9_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R4_of_qnw C.std C.ne (coreW C.S C.I) (hVF5 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF6 : T2AtV3 (fun M ρ => SeedVFResV3R6_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF6 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res11_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res10_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R5_of_qnw C.std C.ne (coreW C.S C.I) C (hVF6 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF7 : T2AtV3 (fun M ρ => SeedVFResV3R7_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF7 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res12_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res11_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R6_of_qnw C.std C.ne (coreW C.S C.I) C (hVF7 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF8 : T2AtV3 (fun M ρ => SeedVFResV3R8_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF8 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res13_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res12_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R7_ofN_qnw (coreW C.S C.I) (hVF8 M ρ rk C hz h2) (hQNd M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF9 : T2AtV3 (fun M ρ => SeedVFResV3R9_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF9 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res14_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res13_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R8_of_qnw (t2BelowAtV3U_of C hz h2 (hBXU2 M ρ rk C hz h2)) C.std C.ne
      (coreW C.S C.I) C hz h2 (hCanon_of_hard (hCanonHard_of_2 hCanH2)) (hSC M ρ rk C hz h2) (hVF9 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF10 : T2AtV3 (fun M ρ => SeedVFResV3R10_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF10 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res15_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res14_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R9_of_qnw C.std C.ne (coreW C.S C.I) C (hVF10 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF11 : T2AtV3 (fun M ρ => SeedVFResV3R11_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF11 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res16_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res15_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R10_of_qnw C.std C.ne (coreW C.S C.I) C (hVF11 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF12 : T2AtV3 (fun M ρ => SeedVFResV3R12_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF12 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res17_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res16_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R11_of_qnw C.std C.ne (coreW C.S C.I) C (hVF12 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF13 : T2AtV3 (fun M ρ => SeedVFResV3R13_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF13 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res18_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res17_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R12_of_qnw C.std C.ne (coreW C.S C.I) (hVF13 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF14 : T2AtV3 (fun M ρ => SeedVFResV3R14_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF14 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res19_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res18_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R13_of_qnw C.std C.ne (coreW C.S C.I) (hVF14 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF15 : T2AtV3 (fun M ρ => SeedVFResV3R15_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF15 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res20_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res19_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R14_of_qnw C.std C.ne (coreW C.S C.I) C (hVF15 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF16 : T2AtV3 (fun M ρ => SeedVFResV3R16_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF16 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res21_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res20_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R15_of_qnw C.std C.ne (coreW C.S C.I) C (hVF16 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF17 : T2AtV3 (fun M ρ => SeedVFResV3R17_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF17 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res22_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res21_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R16_of_qnw C.std C.ne (coreW C.S C.I) C (hVF17 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH3 : HCanonHard3)
    (hVF17 : T2AtV3 (fun M ρ => SeedVFResV3R17_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3 hVF17 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res23_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res22_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 (hCanonHard2_of_3 hCanH3)
    hVF17
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH3 : HCanonHard3)
    (hVF18 : T2AtV3 (fun M ρ => SeedVFResV3R18_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3 hVF18 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res24_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res23_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3
    (fun M ρ rk C hz h2 => seedVFResV3R17_of_qnw C.std C.ne (coreW C.S C.I) C (hVF18 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH3 : HCanonHard3)
    (hVF19 : T2AtV3 (fun M ρ => SeedVFResV3R19_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3 hVF19 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res25_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res24_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3
    (fun M ρ rk C hz h2 => seedVFResV3R18_of_qnw C.std C.ne (coreW C.S C.I) C (hVF19 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH3 : HCanonHard3)
    (hVF20 : T2AtV3 (fun M ρ => SeedVFResV3R20_qnw M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3 hVF20 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res26_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res25_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3
    (fun M ρ rk C hz h2 => seedVFResV3R19_of_qnw C.std C.ne (coreW C.S C.I) C (hVF20 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib : HSibColV2)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib hVF21 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res27_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res26_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 (hCanonHard3_of_sibCol hSib)
    (fun M ρ rk C hz h2 => seedVFResV3R20_of_qnw hSib C.std C.ne (coreW C.S C.I) C (hVF21 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res28_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res27_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 (hSibColV2_of_3 hSib3)
    hVF21
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res29_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res28_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hVF21
    (fun M ρ rk C hz h2 => c2Kids5_of6 C.std C.ne (coreW C.S C.I) hz h2 (hK6 M ρ rk C hz h2))
    hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP


private theorem inv3V3_res30_qnn_qnw :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res29_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hVF21
    hK6
    hC2R4 hFD hQNd hSC hCopy hVD
    (fun M ρ rk C hz h2 => t2VRAK_KAG2_of_P (hAGP M ρ rk C hz h2))
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP


private theorem hGood3_res30_qnn_qnw : WfCofH2.HGood3 := by
  intro M ρ rk hM hS hne hC hR
  obtain ⟨σ, rkS, I⟩ := inv3V3_res30_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP M hM hS hne
  exact good3_congr I.good (agree_of_cons I.cons hC I.rank)
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP


private theorem hEngPath_res30_qnn_qnw : WfCofH3.HEngPath :=
  LB.hEngPath_of (hDropV3_of_inputs hDI) hF hQR
    (inv3V3_res30_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)
    (desc3_of_order (fun hA hB hAS hBE hlt =>
      translation_order_res30_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
        hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP hA hB hAS hBE hlt))
    (hDiagT1_of_RP (rpType_holds
      (hGood3_res30_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)))
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP


private theorem hRootSP_res30_qnn_qnw : WfCofH3.HRootSP := by
  intro M ρ rk hM hC hR
  by_cases hS : M = SRO
  · subst M
    exact False.elim (not_val_SRO (root SRO ρ) ⟨ρ, rk, hC, hR, rfl⟩)
  · by_cases he : M = []
    · subst M
      simp [roots]
    · obtain ⟨σ, rkS, I⟩ := inv3V3_res30_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP M hM hS he
      have hagree := agree_of_cons I.cons hC I.rank
      exact ⟨rootS_congr I.rootS hagree, rootP_congr I.rootP hagree⟩
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

open WfCofH2 WfCofH3 WfCofC1 WfCofC5

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP


private theorem translation_surj_res30L_qnn_qnw
    (hG : HGood3) (hT : HDiagT1) (hE : HEngPath) (hRS : HRootSP)
    (hDL : WfCofC2.HDiagLoc) (hDS : WfCofC2.HDiagStep) (hG0 : HCntAtG0) (hSt : HCntStep0)
    (h1 : WfCofC3.HNoSucc1) (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t := by
  apply WfCofC5.surj_of_C5 (desc3_of_order ?_) hG hT hE hRS hDL hDS hG0 hSt h1 hC hot hvN hlt
  exact fun hA hB hAS hBE hlt =>
    translation_order_res30_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
      hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP


private theorem translation_surj_res33_qnn_qnw
    (hG : WfCofH2.HGood3)
    (hE : WfCofH3.HEngPath) (hRS : WfCofH3.HRootSP)
    (hBT : HDiagStepBumpTop)
    (hG0 : WfCofC5.HCntAtG0) (hSt : WfCofC5.HCntStep0)
    (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res30L_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    hG (hDiagT1_of_RP (rpType_holds hG)) hE hRS (hDiagLoc_holds hG) (hDiagStep_of_BT hBT hG) hG0 hSt (hNoSucc1_of_RP (rpType_holds hG)) hC hot hvN hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP


private theorem translation_surj_res34_qnn_qnw
    (hE : WfCofH3.HEngPath) (hBT : HDiagStepBumpTop)
    (hG0 : WfCofC5.HCntAtG0) (hSt : WfCofC5.HCntStep0)
    (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res33_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    (hGood3_res30_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP) hE
    (hRootSP_res30_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)
    hBT hG0 hSt hC hot hvN hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP


private theorem translation_surj_res35_qnn_qnw
    (hE : WfCofH3.HEngPath) (hArg : HDiagBumpArgNe)
    (hG0 : WfCofC5.HCntAtG0) (hSt : WfCofC5.HCntStep0)
    (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res34_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP hE
    (hDiagStepBumpTop_of_argNe (hGood3_res30_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP) hArg)
    hG0 hSt hC hot hvN hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP


private theorem translation_surj_res36_qnn_qnw
    (hE : WfCofH3.HEngPath)
    (hG0 : WfCofC5.HCntAtG0) (hSt : WfCofC5.HCntStep0)
    (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res35_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP hE
    (hDiagBumpArgNe_holds (hGood3_res30_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP))
    hG0 hSt hC hot hvN hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP


private theorem translation_surj_res37_qnn_qnw
    (hG0 : WfCofC5.HCntAtG0) (hSt : WfCofC5.HCntStep0)
    (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res36_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    (hEngPath_res30_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)
    hG0 hSt hC hot hvN hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP


private theorem translation_surj_res38_qnn_qnw
    (hBB : LB.HT0BaseB) (hBP : LB.HT0BaseP)
    (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res37_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    (LB.hCntAtG0_of (hDropV3_of_inputs hDI) hF hSeeds
      (inv3V3_res30_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)
      hBB hBP)
    (LB.hCntStep0_of (hDropV3_of_inputs hDI) hF hSeeds
      (inv3V3_res30_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)
      hBB hBP)
    hC hot hvN hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP


private theorem translation_surj_res39_qnn_qnw
    (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res38_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    (LB.hT0BaseB_of (hDropV3_of_inputs hDI) hF hSeeds
      (inv3V3_res30_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP))
    (LB.hT0BaseP_of (hDropV3_of_inputs hDI) hF hSeeds
      (inv3V3_res30_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP))
    hC hot hvN hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.AQS
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R5_of_R21_qnn_qnw (hSib : HSibColV2) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (Ctx : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hB : T2BelowAtV3U2 M ρ) (hSC : T2VRASeedC M)
    (hQNd : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc)
    (h : SeedVFResV3R22 M ρ) : SeedVFResV3R5_qnw M ρ := by
  have hM := Ctx.std
  have hS := Ctx.ne
  have I : Inv3W M ρ rk := coreW Ctx.S Ctx.I
  have hCanH2 : HCanonHard2 := hCanonHard2_of_3 (hCanonHard3_of_sibCol hSib)
  have h20 := seedVFResV3R20_of_qnw hSib hM hS I Ctx h
  have h19 := seedVFResV3R19_of_qnw hM hS I Ctx h20
  have h18 := seedVFResV3R18_of_qnw hM hS I Ctx h19
  have h17 := seedVFResV3R17_of_qnw hM hS I Ctx h18
  have h16 := seedVFResV3R16_of_qnw hM hS I Ctx h17
  have h15 := seedVFResV3R15_of_qnw hM hS I Ctx h16
  have h14 := seedVFResV3R14_of_qnw hM hS I Ctx h15
  have h13 := seedVFResV3R13_of_qnw hM hS I h14
  have h12 := seedVFResV3R12_of_qnw hM hS I h13
  have h11 := seedVFResV3R11_of_qnw hM hS I Ctx h12
  have h10 := seedVFResV3R10_of_qnw hM hS I Ctx h11
  have h9 := seedVFResV3R9_of_qnw hM hS I Ctx h10
  have h8 := seedVFResV3R8_of_qnw (t2BelowAtV3U_of Ctx hz h2 hB) hM hS I Ctx hz h2
    (hCanon_of_hard (hCanonHard_of_2 hCanH2)) hSC h9
  have h7 := seedVFResV3R7_ofN_qnw I h8 hQNd
  have h6 := seedVFResV3R6_of_qnw hM hS I Ctx h7
  exact seedVFResV3R5_of_qnw hM hS I Ctx h6
end
end Ytosk.AQS

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.ALbB
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical Ytosk Ytosk.LB Ytosk.ALbE Ytosk.WfQrL1 Ytosk.WfQrL10

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 Ytosk.V3Main Ytosk.V3Main.SeedPF
  Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G in
/-- **The base of the sub-class C1** from `BumpC1Star` and the order residuals. -/
private theorem base_c1_qnn_qnw (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib : HSibColV2)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hStar : BumpC1Star) : BumpBase SubC1 := by
  have hG : HGood3 := fun M ρ rk hM hS hne hC hR => by
    obtain ⟨σ, rkS, I⟩ := hInv M hM hS hne
    exact good3_congr I.good (agree_of_cons I.cons hC I.rank)
  intro A hAs hS hE hz ht hcls hsub ρ rkA hC hRA k σ rk hCN hRN r hr2'
  obtain ⟨⟨r1, q1, hr1', hq1', hncl1⟩, hun'⟩ := hsub
  have S := sInv_std hAs hS
  obtain ⟨hX, hJ⟩ := sInvXJ_std hAs hS
  have hpos : 0 < A.length := List.length_pos_of_ne_nil hE
  have hsrow : TRIO.srow A (A.length - 1) = 2 := by rw [← WfCofH1.lastTy_eq]; exact ht
  obtain ⟨q, hq0, hxb0⟩ := hcls
  have hrx : r < A.length - 1 := par_lt A 2 _ r hr2'
  obtain ⟨L, hLd⟩ : ∃ L, L = A.length - 1 - r := ⟨_, rfl⟩
  have hlen : r + L + 1 = A.length := by omega
  have hL : 0 < L := by omega
  have hxe : A.length - 1 = r + L := by omega
  have hr2 : par A 2 (r + L) = some r := by rw [← hxe]; exact hr2'
  have hq : par A 0 (r + L) = some q := by rw [← hxe]; exact hq0
  have hxb : col A (r + L) = bump A q := by rw [← hxe]; exact hxb0
  have hA0 : Anc0 A r (r + L) := anc0_of_par A 2 r _ hr2
  obtain ⟨he2r, h1lt⟩ := par2_facts hX.z2 (show r + L < A.length by omega) hr2
  have hqr : q ≠ r := by
    intro e
    have := e1_of_col (show col A (r + L) = (entry A 0 q + 1, entry A 1 q, 1) from hxb)
    rw [e] at this; omega
  -- the expansion
  set d0 := entry A 0 (r + L) - entry A 0 r with hd0def
  set d1 := entry A 1 (r + L) - entry A 1 r with hd1def
  have hlen2 : 2 ≤ A.length := by omega
  have hzT : ¬ (TRIO.entry A 0 (A.length - 1) = 0 ∧ TRIO.entry A 1 (A.length - 1) = 0 ∧
      TRIO.entry A 2 (A.length - 1) = 0) := fun h => hz ((col_zero_iff A _).mpr h)
  have hexp : ∀ m, expand A m = TRIO.gexp A r L d0 d1 m := by
    intro m
    have h := expand_eq_gexp A m hlen2 hzT (by rw [hsrow, show A.length - 1 = r + L by omega]; exact hr2)
    rw [hsrow, show A.length - 1 = r + L by omega] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  rw [hexp (k + 2)] at hCN hRN
  have hlN : (TRIO.gexp A r L d0 d1 (k + 2)).length = r + (k + 2) * L := TRIO.gexp_length hlen
  have hkL : 2 * L ≤ (k + 2) * L := Nat.mul_le_mul_right L (by omega)
  -- the invariant and `Good3`
  obtain ⟨ρ0, rk0, I0⟩ := hInv A hAs hS hE
  have C0 := ctx3 hDV hF hAs hS hE I0
  have IW : Inv3W A ρ0 rk0 := coreW C0.S C0.I
  have hag0 := agree_of_cons I0.cons hC I0.rank
  have hGA := hG A ρ rkA hAs hS hE hC hRA
  have hGood : ∀ m, 1 ≤ m → ∀ τ, Cons (TRIO.gexp A r L d0 d1 m) τ → Good3 (TRIO.gexp A r L d0 d1 m) τ := by
    intro m hm τ hτ
    obtain ⟨rk', hR'⟩ := rk_expand_t2 hX hJ hz hsrow I0.rank m hm
    rw [hexp m] at hR'
    have hNs : Std (TRIO.gexp A r L d0 d1 m) := by rw [← hexp m]; exact Std.exp _ hAs
    have hNne : TRIO.gexp A r L d0 d1 m ≠ [] := by
      intro h
      have hl : (TRIO.gexp A r L d0 d1 m).length = r + m * L := TRIO.gexp_length hlen
      rw [h] at hl
      have : L ≤ m * L := Nat.le_mul_of_pos_left L (by omega)
      simp at hl; omega
    exact hG _ τ rk' hNs (ne_SRO_of_rk hR') hNne hτ hR'
  have hGN := hGood (k + 2) (by omega) σ hCN
  have hrA : r < A.length := by omega
  have hpq : par A 0 q = some r := par0_q_t2 hAs hS IW hlen hr2 hq hqr
  have hrq : r < q := par_lt A 0 _ _ hpq
  -- the sub-class
  have hr1e : r1 = r := Option.some.inj (hr1'.symm.trans hr2')
  have hq1e : q1 = q := Option.some.inj (hq1'.symm.trans hq0)
  rw [hr1e, hq1e] at hncl1
  have hun : upg A (r + L - 1) = none := by
    rw [← hxe]; exact hun'
  have hqx : q < r + L := par_lt A 0 _ _ hq
  -- the value of `r` in `N`
  have hR5 := AQS.seedVFResV3R5_of_R21_qnn_qnw hSib C0 hz hsrow (hBXU2 A ρ0 rk0 C0 hz hsrow)
    (hSC A ρ0 rk0 C0 hz hsrow) (hQNd A ρ0 rk0 C0 hz hsrow) (hVF21 A ρ0 rk0 C0 hz hsrow)
  have hRes : CRel A ρ0 r L q :=
    cRel_of hAs hS IW hlen hr2 hq hqr hun (hR5.pf.C1 r L q hlen hr2 hq hqr hncl1 hun)
  obtain ⟨hC0, hR0, hG0, -⟩ := t2_drop_ctxV3 IW (C0.drop (by omega)) hlen
  have hval := seed_r_value_CV3 hAs hS IW C0 hz hsrow hlen hr2 hq hqr hncl1 hRes hC0 hR0 (k + 2)
    (by omega) (fun m h1 _ τ hτ => hGood m h1 τ hτ) σ hCN (hGN.ot_o q (by rw [hlN]; omega))
    (cl_vals hCN hGN (by rw [hlN]; omega)).2
  rw [show k + 2 - 1 = k + 1 by omega] at hval
  obtain ⟨hXz, hXs, hst⟩ := hStar A ρ0 rk0 C0 hz hsrow r L q hlen hr2 hq hqr hncl1 hun
  have hoA : ρ0.o r = psi (ρ0.v r) (argT A ρ0 r) z := o_cl_eq IW.cons IW.good hrA
  -- `sh^k(X₁) < sh^{k+1}(X₁)`
  have hVot : isOT (ρ0.v r) = true := IW.good.ot_v r hrA
  have hrT : r < (A.take (r + L)).length := by rw [List.length_take]; omega
  have hX1ot : isOT (t2X1 A r L (drop1 A (r + L) rk0)) = true := by
    have h := hG0.ot_o r hrT
    rw [o_cl_eq hC0 hG0 hrT] at h
    exact isOT_arg h
  have hstr := (shIt_lt hVot (qnS_ot IW hrA L q) (qnS_gt A ρ0 r L q) hX1ot
    (c1_strict_holds hAs hS IW C0 hlen hr2 hq hqr hncl1 hun _ hC0) k).2
  have hoA' : ρ.o r = psi (ρ.v r) (argT A ρ0 r) z := by
    rw [← (hag0 r hrA).1, ← (hag0 r hrA).2]; exact hoA
  refine ⟨?_, argT A ρ0 r, hoA', hXz, hXs⟩
  rw [← (hag0 r hrA).1, hoA, hval, fsD_psi hXz hXs]
  exact psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, lt_of_le_of_lt (hst _ hC0 k) hstr⟩)
end
end Ytosk.ALbB

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.ALbB
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical Ytosk Ytosk.LB Ytosk.ALbE Ytosk.WfQrL1 Ytosk.WfQrL10

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G in
/-- **`HCntRoot2` on the sub-class C of class bump** from the statement `BumpC1Star` about `A` and `A.take x`
(C1), the base of C2, and the order residuals. -/
private theorem hCntRoot2BumpC_of_star_qnn_qnw (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib : HSibColV2)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hStar : BumpC1Star) (hC2 : BumpBase SubC2) : HCntRoot2BumpC := by
  intro A hAs hS hE hz ht hcls hsub
  by_cases hun : upg A (A.length - 1 - 1) = none
  · exact hCntRoot2Bump_of_base hDV hF hBXU2 hInv
      (base_c1_qnn_qnw hDV hF hBXU2 hSib hVF21 hQNd hSC hInv hStar) A hAs hS hE hz ht hcls ⟨hsub, hun⟩
  · exact hCntRoot2Bump_of_base hDV hF hBXU2 hInv hC2 A hAs hS hE hz ht hcls ⟨hsub, hun⟩
end
end Ytosk.ALbB

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.ALbB
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem hCntRoot2Bump_of_leavesA_qnn_qnw (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib : HSibColV2)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hRC : C1RuleCA) (hRB : C1RuleBA) (hC2 : BumpBase SubC2) : HCntRoot2Bump :=
  hCntRoot2Bump_of hDV hF hBXU2
    (hCanon_of_hard (hCanonHard_of_2 (hCanonHard2_of_3 (hCanonHard3_of_sibCol hSib)))) hInv
    (hCntRoot2BumpC_of_star_qnn_qnw hDV hF hBXU2 hSib hVF21 hQNd hSC hInv
      (bumpC1Star_of_rulesA c1Form_holds hRC hRB) hC2)
end
end Ytosk.ALbB

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.LbT2Asm
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem hCntRoot2_of_leaves_qnn_qnw (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib : HSibColV2)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2) :
    WfCofC3.HCntRoot2 := by
  refine ALbU.hCntRoot2_of_cls
    (ALbB.hCntRoot2Bump_of_leavesA_qnn_qnw hDV hF hBXU2 hSib hVF21 hQNd hSC hInv hRC hRB hC2)
    (ALbU.hCntRoot2Upg_on (ALbU.hCntRoot2Upg_holds hDV hF hBXU2 hInv)) ?_
  intro A hA hS hE hz ht hcls
  exact ALbC.hCntRoot2Cnt_of hDV hF hBXU2 hInv A hA hS hE hz ht (ALbU.cnt_cls_parts hcls hE)
end
end Ytosk.LbT2Asm

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.LbT2Asm
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP


private theorem hCntRoot2_res_qnn_qnw
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2) :
    WfCofC3.HCntRoot2 :=
  hCntRoot2_of_leaves_qnn_qnw (hDropV3_of_inputs hDI) hF hBXU2 (hSibColV2_of_3 hSib3)
    hVF21 hQNd hSC (inv3V3_res30_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP) hRC hRB hC2
end
end Ytosk.LbT2Asm

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP


private theorem translation_surj_res40_qnn_qnw
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res39_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    (LbT2Asm.hCntRoot2_res_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP hRC hRB hC2) hot hvN hlt
end
end Ytosk.V3Main.SeedPF

-- Repaired bundle/conversion from V3TopQNN.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hSC hCopy hVD hAGP


/-- Surjectivity without the qnDomF residual. -/
theorem translation_surj_res42
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res40_qnn_qnw hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD (fun M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL =>
      Ytosk.AQN.t2VRAQNDomN_holds C.std C.ne (coreW C.S C.I) hlen hr hq hqr hCL) hSC hCopy hVD hAGP
    hRC hRB hC2 hot hvN hlt
end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.V3Main.SeedPF.translation_order_res32
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res42
