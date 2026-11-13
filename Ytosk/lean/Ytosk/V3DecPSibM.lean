import Ytosk.V3QRNoSwitchD

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- The remaining untopped bound expressed solely in the original valuation. -/
def DecPSibM (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] → topped (M.take (r + L)) c0 = false →
    ((∃ d ∈ children M q, d < r + L ∧ children M d ≠ []) ∨ (∃ w ∈ children M r, c0 < w ∧ w < q)) →
    ρ.v q ≤ ρ.v c0

theorem decPUntopR2_of_sib {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hun : upg M (r + L - 1) = none) (h : DecPSibM M ρ r L q) : DecPUntopR2 M ρ r L q := by
  intro τ hτ Lc c0 hCL htop hcase
  have hcCL : c0 ∈ CL (M.take (r + L)) r := by rw [hCL]; simp
  have hcT := (mem_children (cl_mem_children hcCL)).2
  have hc0x : c0 < r + L := by rw [List.length_take] at hcT; omega
  rw [v_take_of_untopped I hlen hc0x htop hτ]
  exact lt_of_lt_of_le (qn_vqlt hM hS I hlen hr hq hqr) (h Lc c0 hCL htop hcase)

#print axioms decPUntopR2_of_sib

/-- Seed residuals with the untopped sibling comparison stated solely in M. -/
structure SeedPFResV3R18 (M : Mat) (ρ : Valn) : Prop where
  qr : ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some r →
    (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] → QRNoSwitchD M ρ r L Lc
  C1ut : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → DecPSibM M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r

theorem seedPFResV3R17_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedPFResV3R18 M ρ) : SeedPFResV3R17 M ρ :=
  ⟨h.qr, fun r L q hlen hr hq hqr hncl hun =>
    decPUntopR2_of_sib hM hS I Ctx hlen hr hq hqr hncl hun (h.C1ut r L q hlen hr hq hqr hncl hun),
    h.C2r⟩

/-- `SeedVFResV3R19` with `SeedPFResV3R18`. -/
structure SeedVFResV3R20 (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R18 M ρ
  qnDomF : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r

theorem seedVFResV3R19_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R20 M ρ) : SeedVFResV3R19 M ρ :=
  ⟨seedPFResV3R17_of hM hS I Ctx h.pf, h.qnDomF, h.C2r⟩

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH3 : HCanonHard3)
    (hVF20 : T2AtV3 (fun M ρ => SeedVFResV3R20 M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3 hVF20 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG

/-- **Order preservation of the translation below SRO** from the current residuals (`SeedVFResV3R20`). -/
theorem translation_order_res26
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res25 hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3
    (fun M ρ rk C hz h2 => seedVFResV3R19_of C.std C.ne (coreW C.S C.I) C (hVF20 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt

/-- **Surjectivity of the translation below SRO** from the current residuals and `EvalFSNZ 2`. -/
theorem translation_surj_res26 (hFS : EvalFSNZ 2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res25 hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3
    (fun M ρ rk C hz h2 => seedVFResV3R19_of C.std C.ne (coreW C.S C.I) C (hVF20 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hFS hot hvN hlt

end

#print axioms translation_order_res26
#print axioms translation_surj_res26

end Ytosk.V3Main.SeedPF
