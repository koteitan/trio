import Ytosk.V3DecPSibM
import Ytosk.V3TopT2B

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- The canonical sibling need follows from the general equal-column sibling condition. -/
theorem hCanonHard3_of_sibCol (h : HSibColV2) : HCanonHard3 := by
  intro N σ rk hN hS hC hR hG
  have hX := (sInvXJ_std hN hS).1
  have hW := sibColW_of_U hX hC hG (h N σ rk hN hS hC hR hG)
  intro p a b ha hb hab hnext ha1 ha2 _hpa hb1 hb2 _hpb _hup _htop _hno _hcnt _hca _hbb _hnon
  apply hW p a b ha hb hab hnext
  rw [entry_col N a, entry_col N b, hX.r0p a p (mem_children_iff.mp ha).2,
    hX.r0p b p (mem_children_iff.mp hb).2, ha1, hb1, ha2, hb2]

/-- The original-valuation decP comparison follows along the equal-column sibling chain. -/
theorem decPSibM_of_sibCol {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (h : SibColW M ρ) : DecPSibM M ρ r L q := by
  intro Lc c0 hCL _htop _hcase
  obtain ⟨hpq, hnqT, _hxb⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hc0CL : c0 ∈ CL (M.take (r + L)) r := by rw [hCL]; simp
  have hc0T := cl_mem_children hc0CL
  have hc0T' : c0 < (M.take (r + L)).length := (mem_children hc0T).2
  have hc0x : c0 < r + L := by rw [List.length_take] at hc0T'; omega
  have hc0M : c0 ∈ children M r := by
    rw [children_take] at hc0T; exact (List.mem_filter.mp hc0T).1
  have hpc0 : par M 0 c0 = some r := (mem_children_iff.mp hc0M).2
  have hcc0 : Counted (M.take (r + L)) r c0 := by
    have := (List.mem_filter.mp hc0CL).2; simpa using this
  have hc0q : c0 ≠ q := by rintro rfl; exact hnqT hcc0
  -- `q` is the largest child of `r`
  have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
  have hxr : r + L ∉ children M r := fun h => by
    have := (mem_children_iff.mp h).2; rw [hq] at this; cases this; exact hqr rfl
  have hmax : ∀ d ∈ children M r, d ≤ q := by
    intro d hd
    by_contra hlt
    have hdl := (mem_children hd).2
    have hdx : d ≠ r + L := fun e => hxr (e ▸ hd)
    have hpd := (mem_children_iff.mp hd).2
    have h1 := ((par0_spec M).mp hpd).2.2 q (by omega) (by omega)
    have h2 := ((par0_spec M).mp hq).2.1
    have h3 := ((par0_spec M).mp hq).2.2 d (by omega) (by omega)
    omega
  have hc0lq : c0 < q := lt_of_le_of_ne (hmax c0 hc0M) hc0q
  have key : ∀ n w, q - w = n → w ∈ children M r → c0 ≤ w → w ≤ q → ρ.v q ≤ ρ.v w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hwn hw hc0w hwq
      rcases Nat.eq_or_lt_of_le hwq with rfl | hwq'
      · exact le_refl _
      obtain ⟨w', hw', hww', hw'q, hnb⟩ := next_child hw hqM hwq'
      have hcol : col M w' = col M w :=
        decPColEqU_holds hM hS I hlen hr hq hqr hncl Lc c0 hCL w w' hw hw' hc0w hww' hw'q hnb
      have hval : ρ.v w' ≤ ρ.v w := h r w w' hw hw' hww'
        (fun e he hwe => by by_contra hn; exact hnb e he ⟨hwe, by omega⟩) hcol.symm
      exact le_trans (ih (q - w') (by omega) w' rfl hw' (by omega) hw'q) hval
  exact key (q - c0) c0 rfl hc0M le_rfl (le_of_lt hc0lq)

#print axioms hCanonHard3_of_sibCol
#print axioms decPSibM_of_sibCol

/-- Seed residuals after deriving the untopped sibling comparison from HSibColV2. -/
structure SeedPFResV3R19 (M : Mat) (ρ : Valn) : Prop where
  qr : ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some r →
    (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] → QRNoSwitchD M ρ r L Lc
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r

theorem seedPFResV3R18_of (hSib : HSibColV2)
    {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedPFResV3R19 M ρ) : SeedPFResV3R18 M ρ :=
  ⟨h.qr, fun r L q hlen hr hq hqr hncl _hun =>
    decPSibM_of_sibCol (r := r) (L := L) (q := q) hM hS I hlen hr hq hqr hncl
      (sibColW_of_U (sInvXJ_std hM hS).1 I.cons I.good (hSib M ρ rk hM hS I.cons I.rank I.good)),
    h.C2r⟩

/-- `SeedVFResV3R20` with `SeedPFResV3R19`. -/
structure SeedVFResV3R21 (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R19 M ρ
  qnDomF : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r

theorem seedVFResV3R20_of (hSib : HSibColV2) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R21 M ρ) : SeedVFResV3R20 M ρ :=
  ⟨seedPFResV3R18_of hSib hM hS I Ctx h.pf, h.qnDomF, h.C2r⟩

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib : HSibColV2)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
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

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib hVF21 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG

/-- **Order preservation of the translation below SRO** from the current residuals (`SeedVFResV3R21`). -/
theorem translation_order_res27
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res26 hDI hF hAbsU hSeeds hQR hQN hBXU2 (hCanonHard3_of_sibCol hSib)
    (fun M ρ rk C hz h2 => seedVFResV3R20_of hSib C.std C.ne (coreW C.S C.I) C (hVF21 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt

/-- **Surjectivity of the translation below SRO** from the current residuals and `EvalFSNZ 2`. -/
theorem translation_surj_res27 (hFS : EvalFSNZ 2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res26 hDI hF hAbsU hSeeds hQR hQN hBXU2 (hCanonHard3_of_sibCol hSib)
    (fun M ρ rk C hz h2 => seedVFResV3R20_of hSib C.std C.ne (coreW C.S C.I) C (hVF21 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hFS hot hvN hlt

end

#print axioms translation_order_res27
#print axioms translation_surj_res27

end Ytosk.V3Main.SeedPF
