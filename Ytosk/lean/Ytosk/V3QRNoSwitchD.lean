import Ytosk.V3DecPUntopB

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- With no upgrade from x - 1, every call strictly between r and its last child x is unchanged. -/
private theorem qr_no_chg_after_r {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (I : Inv3W M ρ rk) {r x : Nat} (hx : x + 1 = M.length)
    (hq : par M 0 x = some r) (hun : upg M (x - 1) = none) :
    ∀ b d, ChgX M x b d → ¬ (r < d ∧ d < x) := by
  apply chg_free_reg hx I.r0p I.z2 I.sd I.z1 I.uat I.uab hun
    (Reg := fun d => r < d ∧ d < x) (fun _ hd => hd.2)
  · intro i c hi hc
    have hic := (mem_children hc).1
    have hcM := (mem_children hc).2
    refine ⟨by omega, ?_⟩
    by_contra hn
    have heq : c = x := by omega
    have hp := (mem_children_iff.mp hc).2
    rw [heq, hq] at hp
    have hir := Option.some.inj hp
    omega
  · intro i hi hn hu
    have hix : i = x - 1 := by
      by_contra hne
      exact hn ⟨by omega, by omega⟩
    rw [hix, hun] at hu
    cases hu

/-- The last counted child before x keeps its value; a nonempty child list is not needed. -/
theorem qr_c_unchanged {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (I : Inv3W M ρ rk) {r L : Nat} {Lc : List Nat}
    (hlen : r + L + 1 = M.length) (hq : par M 0 (r + L) = some r)
    (hCL : CL M r = Lc ++ [r + L]) (hun : upg M (r + L - 1) = none)
    {τ : Valn} (hτ : Cons (M.take (r + L)) τ) {L' : List Nat} {c : Nat}
    (hLc : Lc = L' ++ [c]) : τ.o c = ρ.o c := by
  have hcLc : c ∈ Lc := by rw [hLc]; simp
  have hcCL : c ∈ CL M r := by rw [hCL]; exact List.mem_append_left _ hcLc
  have hrc : r < c := (mem_children (cl_mem_children hcCL)).1
  have hs : (CL M r).Pairwise (· < ·) := (children_sorted M r).filter _
  rw [hCL] at hs
  have hcx : c < r + L := (List.pairwise_append.mp hs).2.2 c hcLc (r + L) (by simp)
  have hRk : Rk (M.take (r + L)) rk :=
    rk_take_all I.rank I.r0p I.z2 I.sd I.z1 I.uab (r + L) (by omega)
  apply (chg_off hlen I.cons I.good hτ hRk c hcx).1
  intro hchg
  exact qr_no_chg_after_r I hlen hq hun true c hchg ⟨hrc, hcx⟩

/-- Only an upgrade from the removed boundary can leave the QR comparison unresolved. -/
def QRNoSwitchD (M : Mat) (ρ : Valn) (r L : Nat) (Lc : List Nat) : Prop :=
  upg M (r + L - 1) ≠ none → QRNoSwitchC M ρ r L Lc

theorem qrNoSwitchC_of_D {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) {r L : Nat} {Lc : List Nat}
    (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some r) (hXu : ∀ i, upg M i ≠ some (r + L))
    (hCL : CL M r = Lc ++ [r + L]) (hD : QRNoSwitchD M ρ r L Lc) : QRNoSwitchC M ρ r L Lc := by
  by_cases hun : upg M (r + L - 1) = none
  swap
  · exact hD hun
  intro τ hτ L' c s y y' hLc hsy hsy' _hy' _hle _hB hlt _hpsi
  have heq := qr_c_unchanged I hlen hq hCL hun hτ hLc
  rw [hsy, hsy'] at heq
  simp only [psi.injEq] at heq
  rw [heq.2.1]
  exact hlt

#print axioms qr_c_unchanged
#print axioms qrNoSwitchC_of_D

/-- Seed residuals with QR comparison needed only when the boundary upgrades. -/
structure SeedPFResV3R17 (M : Mat) (ρ : Valn) : Prop where
  qr : ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some r →
    (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] → QRNoSwitchD M ρ r L Lc
  C1ut : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → DecPUntopR2 M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r

theorem seedPFResV3R16_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedPFResV3R17 M ρ) : SeedPFResV3R16 M ρ :=
  ⟨fun r L hlen hr hq hXu Lc hLc =>
    qrNoSwitchC_of_D hM hS I Ctx hlen hr hq hXu hLc (h.qr r L hlen hr hq hXu Lc hLc),
    h.C1ut, h.C2r⟩

/-- `SeedVFResV3R18` with `SeedPFResV3R17`. -/
structure SeedVFResV3R19 (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R17 M ρ
  qnDomF : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r

theorem seedVFResV3R18_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R19 M ρ) : SeedVFResV3R18 M ρ :=
  ⟨seedPFResV3R16_of hM hS I Ctx h.pf, h.qnDomF, h.C2r⟩

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH3 : HCanonHard3)
    (hVF19 : T2AtV3 (fun M ρ => SeedVFResV3R19 M ρ))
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

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3 hVF19 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG

/-- **Order preservation of the translation below SRO** from the current residuals (`SeedVFResV3R19`). -/
theorem translation_order_res25
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res24 hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3
    (fun M ρ rk C hz h2 => seedVFResV3R18_of C.std C.ne (coreW C.S C.I) C (hVF19 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt

/-- **Surjectivity of the translation below SRO** from the current residuals and `EvalFSNZ 2`. -/
theorem translation_surj_res25 (hFS : EvalFSNZ 2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res24 hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3
    (fun M ρ rk C hz h2 => seedVFResV3R18_of C.std C.ne (coreW C.S C.I) C (hVF19 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hFS hot hvN hlt

end

#print axioms translation_order_res25
#print axioms translation_surj_res25

end Ytosk.V3Main.SeedPF
