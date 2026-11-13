import Ytosk.V3QRNoSwitchB

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- The last child's nonzero argument survives dropping the last column; its subscript stays fixed. -/
theorem qr_c_facts {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) {r L : Nat} {Lc : List Nat}
    (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r) (hq : par M 0 (r + L) = some r)
    (hCL : CL M r = Lc ++ [r + L]) {τ : Valn} (hτ : Cons (M.take (r + L)) τ)
    {L' : List Nat} {c : Nat} {s y s' y' : T} (hLc : Lc = L' ++ [c])
    (hsy : ρ.o c = psi s y z) (hsy' : τ.o c = psi s' y' z) (hy : y ≠ z) :
    y' ≠ z ∧ s = s' ∧ y' ≤ y := by
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hL0 : 0 < L := by omega
  have hrM : r < M.length := by omega
  have hrT : r < (M.take (r + L)).length := by rw [List.length_take]; omega
  have hx1 : M.length - 1 = r + L := by omega
  have hcnt := counted_take_last (M := M) (by omega) I.r0p I.z2 I.sd I.z1 I.uat
  rw [hx1] at hcnt
  -- `CL_T(r) = Lc`
  have hxc : r + L ∈ children M r := mem_children_iff.mpr ⟨by omega, hq⟩
  have hsplit := children_split_x hlen hxc
  have hxcnt : Counted M r (r + L) := by
    have : r + L ∈ CL M r := by rw [hCL]; simp
    simpa using (List.mem_filter.mp this).2
  have hCLT : CL (M.take (r + L)) r = Lc := by
    have h1 : CL M r = ((children M r).filter (fun d => decide (d < r + L))).filter
        (fun c => decide (Counted M r c)) ++ [r + L] := by
      unfold CL; conv_lhs => rw [hsplit, List.filter_append]
      simp [hxcnt]
    rw [hCL] at h1
    have h2 := (List.append_inj' h1 rfl).1
    rw [h2]; unfold CL; rw [children_take]
    apply List.filter_congr
    intro d hd
    have hd' := List.mem_filter.mp hd
    have hdx : d < r + L := by simpa using hd'.2
    have hdr : d ≠ r := by have := (mem_children hd'.1).1; omega
    simp only [decide_eq_decide]
    constructor
    · intro h; exact hcnt r d (by omega) (by rw [children_take]; exact hd) h
    · intro h; exact counted_take_of hlen hL0 hq hdx hdr h hrx
  have hcCLT : c ∈ CL (M.take (r + L)) r := by rw [hCLT, hLc]; simp
  have hcT : c < (M.take (r + L)).length := (mem_children (cl_mem_children hcCLT)).2
  have hcx : c < r + L := by rw [List.length_take] at hcT; omega
  have hcM : c ∈ children M r := by
    have hc := cl_mem_children hcCLT
    rw [children_take] at hc
    exact (List.mem_filter.mp hc).1
  have hcr : c ≠ r := by have := (mem_children hcM).1; omega
  have hcML : c < M.length := by omega
  have harg : y = spArg (ρ.v c) z (sumN ((CL M c).map ρ.o)) := by
    have he := o_cl_eq I.cons I.good hcML
    rw [hsy] at he
    simp only [psi.injEq] at he
    exact he.2.1
  have hnon : CL M c ≠ [] := by
    intro hn
    apply hy
    rw [harg, hn]
    rfl
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hnon
  have hechild : e ∈ children M c := cl_mem_children he
  have heT : e ∈ children (M.take (r + L)) c := by
    rw [children_take_ne_r hlen hL0 hq hcr]
    exact hechild
  have hex : e < r + L := by
    have := (mem_children heT).2
    rw [List.length_take] at this
    omega
  have her : e ≠ r := by
    have := (mem_children hcM).1
    have := (mem_children hechild).1
    omega
  have hecnt : Counted M c e := by simpa using (List.mem_filter.mp he).2
  have hecntT : Counted (M.take (r + L)) c e :=
    counted_take_of hlen hL0 hq hex her hecnt hcx
  have hy' : y' ≠ z := by
    obtain ⟨a, hoa, ha⟩ := o_arg_ne_z hτ hcT heT hecntT
    rw [hsy'] at hoa
    simp only [psi.injEq] at hoa
    rw [hoa.2.1]
    exact ha
  have hCLTc : CL (M.take (r + L)) r = L' ++ [c] := hCLT.trans hLc
  obtain ⟨yM, hyM, hyy⟩ := t2SVc0'_of_dropV3 I Ctx hlen hr τ hτ L' c hCLTc s' y' hsy' hy'
  rw [hsy] at hyM
  simp only [psi.injEq] at hyM
  rw [← hyM.2.1] at hyy
  exact ⟨hy', hyM.1, hyy⟩

/-- Only preservation of the argument comparison remains in the QR trigger. -/
def QRNoSwitchC (M : Mat) (ρ : Valn) (r L : Nat) (Lc : List Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ L' c s y y', Lc = L' ++ [c] → ρ.o c = psi s y z → τ.o c = psi s y' z →
    y' ≠ z → y' ≤ y →
    spArg (ρ.v r) z (sumN (L'.map ρ.o)) ≠ z →
    lt (spArg (ρ.v r) z (sumN (L'.map ρ.o))) y = true → lt (psi (ρ.v r) z z) (psi s y z) = true →
    lt (spArg (ρ.v r) z (sumN (L'.map ρ.o))) y' = true

/-- The second component of QR no-switch follows from the common child facts. -/
theorem qrNoSwitchB_of_C {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) {r L : Nat} {Lc : List Nat}
    (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some r) (hXu : ∀ i, upg M i ≠ some (r + L))
    (hCL : CL M r = Lc ++ [r + L]) (hC : QRNoSwitchC M ρ r L Lc) : QRNoSwitchB M ρ r L Lc := by
  intro τ hτ L' c s y s' y' hLc hsy hsy' hB0 htrig
  have hy : y ≠ z := by
    intro hy0
    rw [hy0] at htrig
    exact T.not_lt_z _ htrig.1
  obtain ⟨hy', hss, hle⟩ := qr_c_facts I Ctx hlen hr hq hCL hτ hLc hsy hsy' hy
  subst s'
  refine ⟨hC τ hτ L' c s y y' hLc hsy hsy' hy' hle hB0 htrig.1 htrig.2, ?_⟩
  change psi (ρ.v r) z z < psi s y' z
  have ht : psi (ρ.v r) z z < psi s y z := htrig.2
  rw [psi_lt_psi_z_iff] at ht ⊢
  rcases ht with hVs | ⟨hVs, _⟩
  · exact Or.inl hVs
  · refine Or.inr ⟨hVs, ?_⟩
    cases y' with
    | z => exact False.elim (hy' rfl)
    | psi a b d => exact T.z_lt_psi a b d

#print axioms qr_c_facts
#print axioms qrNoSwitchB_of_C

/-- Seed residuals with only the argument comparison left in QR no-switch. -/
structure SeedPFResV3R14 (M : Mat) (ρ : Valn) : Prop where
  qr : ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some r →
    (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] → QRNoSwitchC M ρ r L Lc
  C1ut : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → DecPUntop M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r

theorem seedPFResV3R13_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedPFResV3R14 M ρ) : SeedPFResV3R13 M ρ :=
  ⟨fun r L hlen hr hq hXu Lc hLc =>
    qrNoSwitchB_of_C hM hS I Ctx hlen hr hq hXu hLc (h.qr r L hlen hr hq hXu Lc hLc),
    h.C1ut, h.C2r⟩

/-- `SeedVFResV3R15` with `SeedPFResV3R14`. -/
structure SeedVFResV3R16 (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R14 M ρ
  qnDomF : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r

theorem seedVFResV3R15_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R16 M ρ) : SeedVFResV3R15 M ρ :=
  ⟨seedPFResV3R13_of hM hS I Ctx h.pf, h.qnDomF, h.C2r⟩

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF16 : T2AtV3 (fun M ρ => SeedVFResV3R16 M ρ))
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

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF16 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG

/-- **Order preservation of the translation below SRO** from the current residuals (`SeedVFResV3R16`). -/
theorem translation_order_res21
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res20 hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R15_of C.std C.ne (coreW C.S C.I) C (hVF16 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt

/-- **Surjectivity of the translation below SRO** from the current residuals and `EvalFSNZ 2`. -/
theorem translation_surj_res21 (hFS : EvalFSNZ 2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res20 hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R15_of C.std C.ne (coreW C.S C.I) C (hVF16 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hFS hot hvN hlt

end

#print axioms translation_order_res21
#print axioms translation_surj_res21

end Ytosk.V3Main.SeedPF
