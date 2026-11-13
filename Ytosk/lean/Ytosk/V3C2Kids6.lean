import Ytosk.V3SibColLeaf

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- A parent crossing the boundary at c0 must be r. -/
private theorem c2_parent_boundary {M : Mat} {r c0 : Nat}
    (hpc0 : par M 0 c0 = some r)
    (hsub : ∀ i, r < i → i < M.length → Anc0 M r i)
    {i c : Nat} (hc : c ∈ children M i) (hc0c : c0 ≤ c) : i = r ∨ c0 ≤ i := by
  by_cases hi : c0 ≤ i
  · exact Or.inr hi
  have hrc0 := par_lt M 0 c0 r hpc0
  have hpc := (mem_children_iff.mp hc).2
  have hArc := hsub c (by omega) (mem_children hc).2
  have hAri := anc0_par hArc (by omega) hpc
  have hAic0 := anc_between (anc0_of_child hc) c0 (by omega) hc0c
  have hAir := anc0_par hAic0 (by omega) hpc0
  exact Or.inl (by have := hAri.le; have := hAir.le; omega)

/-- The C2 dependency closure without the length-one shape hypothesis. -/
theorem depS_C2_gen {M : Mat} {rk : Bool → Nat → Nat} (hR : Rk M rk) {q r c0 : Nat}
    (hpq : par M 0 q = some r) (hqb : col M q ≠ bump M r) (he2r : entry M 2 r = 0)
    (hpc0 : par M 0 c0 = some r) (hc0q : c0 < q)
    (hsub : ∀ i, r < i → i < M.length → Anc0 M r i)
    (hup : upg M (c0 - 1) ≠ some c0) :
    ∀ {b i}, DepS M (SC2 M q r) b i → i < M.length →
      Anc0 M q i ∨ rk true r ≤ rk b i ∨ c0 ≤ i := by
  intro b i h
  induction h with
  | @seed b i hs =>
    intro _
    rcases hs with hA | ⟨rfl, rfl⟩
    · exact Or.inl hA
    · exact Or.inr (Or.inl (le_refl _))
  | @ochild i c hc hcb hcu _ ih =>
    intro hi
    have hrk := (hR _ hi).2.1 _ hc hcb hcu
    have hpc := (mem_children_iff.mp hc).2
    rcases ih (mem_children hc).2 with hA | hle | hbig
    · by_cases hcq : c = q
      · subst c
        have hir : i = r := by rw [hpc] at hpq; exact Option.some.inj hpq
        subst i
        exact Or.inr (Or.inl (le_refl _))
      · exact Or.inl (anc0_par hA (Ne.symm hcq) hpc)
    · exact Or.inr (Or.inl (by omega))
    · rcases c2_parent_boundary hpc0 hsub hc hbig with rfl | hbig
      · exact Or.inr (Or.inl (le_refl _))
      · exact Or.inr (Or.inr hbig)
  | @ov i _ ih =>
    intro hi
    have := (hR _ hi).1
    rcases ih hi with hA | hle | hbig
    · exact Or.inl hA
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr hbig)
  | @vpar i m h1 hm _ ih =>
    intro hi
    have hmi := par_lt M 1 i m hm
    have hrk := ((hR _ hi).2.2 h1).1 _ hm
    rcases ih (by omega) with hA | hle | hbig
    · exact Or.inl (Anc0.trans hA (anc0_of_par M 1 m i hm))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  | @vupg i k h1 h2 hk _ ih =>
    intro hi
    have hrk := ((hR _ hi).2.2 h1).2.1 h2 _ hk
    obtain ⟨_, _, _, _, hcase⟩ := upg_spec hk
    rcases ih (upg_lt hi hk) with hA | hle | hbig
    · rcases hcase with hk1 | ⟨hAk, _⟩
      · by_cases hkq : k = q
        · exact Or.inr (Or.inr (by omega))
        · have hqk := hA.le
          exact Or.inl (anc_between hA i (by omega) (by omega))
      · exact Or.inl (Anc0.trans hA hAk)
    · exact Or.inr (Or.inl (by omega))
    · rcases hcase with hk1 | ⟨hAk, _⟩
      · by_cases hci : c0 ≤ i
        · exact Or.inr (Or.inr hci)
        · have hik : i = c0 - 1 := by omega
          have hkc : k = c0 := by omega
          exact False.elim (hup (by rw [← hik, ← hkc]; exact hk))
      · exact Or.inr (Or.inr (by have := hAk.le; omega))
  | @vbump i j k h1 h2 hj hjb hk _ ih =>
    intro hi
    have hrk := ((hR _ hi).2.2 h1).2.2 h2 _ hj hjb _ hk
    have hpk := (mem_children_iff.mp hk).2
    have hpj := (mem_children_iff.mp hj).2
    rcases ih (mem_children hk).2 with hA | hle | hbig
    · by_cases hkq : k = q
      · subst k
        have hjr : j = r := by rw [hpk] at hpq; exact Option.some.inj hpq
        subst j
        have := e2_of_col (show col M r = (entry M 0 i + 1, entry M 1 i, 1) from hjb)
        omega
      · have hAj : Anc0 M q j := anc0_par hA (Ne.symm hkq) hpk
        by_cases hjq : j = q
        · subst j
          have hir : i = r := by rw [hpj] at hpq; exact Option.some.inj hpq
          subst i
          exact absurd hjb hqb
        · exact Or.inl (anc0_par hAj (Ne.symm hjq) hpj)
    · exact Or.inr (Or.inl (by omega))
    · rcases c2_parent_boundary hpc0 hsub hk hbig with hjr | hjbig
      · subst j
        have := e2_of_col (show col M r = (entry M 0 i + 1, entry M 1 i, 1) from hjb)
        omega
      · rcases c2_parent_boundary hpc0 hsub hj hjbig with hir | hibig
        · subst i
          exact absurd he2r h2
        · exact Or.inr (Or.inr hibig)

#print axioms depS_C2_gen

/-- Only an upgrade into c0 can leave the earlier-child agreement unresolved. -/
def T2C2Kids6 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∀ Lc0 c0, CL M r = Lc0 ++ [c0] → ¬ C2Len1 M q c0 →
      (upg M (c0 - 1) = some c0 → ∀ d ∈ Lc0, σ.o d = ρ.o d) ∧
      (CL M c0 ≠ [] → ∀ s y, σ.o c0 = psi s y z → y ≠ z → ∃ yM, ρ.o c0 = psi s yM z ∧ y ≤ yM)

def C2Kids6 (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2Kids6 M ρ r L q

theorem c2Kids5_of6 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (h : C2Kids6 M ρ) : C2Kids5 M ρ := by
  intro r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN Lc0 c0 hT hnLen
  obtain ⟨hprev, hlast⟩ := h r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN Lc0 c0 hT hnLen
  refine ⟨?_, hlast⟩
  by_cases hup : upg M (c0 - 1) = some c0
  · exact hprev hup
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have he2r : entry M 2 r = 0 := (par2_facts I.z2 (show r + L < M.length by omega) hr).1
  have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
  have hqb : col M q ≠ bump M r := by
    intro hb
    have := I.be r q hqM hb
    omega
  have hc0CL : c0 ∈ CL M r := by rw [hT]; simp
  have hc0c := cl_mem_children hc0CL
  have hpc0 : par M 0 c0 = some r := (mem_children_iff.mp hc0c).2
  have hc0qne : c0 ≠ q := by
    intro heq
    exact hncl ⟨Lc0, by rw [← heq]; exact hT⟩
  have hxr : r + L ∉ children M r := by
    intro hc
    have hp := (mem_children_iff.mp hc).2
    rw [hq] at hp
    exact hqr (Option.some.inj hp)
  have hmax : ∀ d ∈ children M r, d ≤ q := by
    intro d hd
    by_contra hlt
    have hdM := (mem_children hd).2
    have hdx : d ≠ r + L := fun heq => hxr (heq ▸ hd)
    have hpd := (mem_children_iff.mp hd).2
    have h1 := ((par0_spec M).mp hpd).2.2 q (by omega) (by omega)
    have h2' := ((par0_spec M).mp hq).2.1
    have h3 := ((par0_spec M).mp hq).2.2 d (by omega) (by omega)
    omega
  have hc0q : c0 < q := lt_of_le_of_ne (hmax c0 hc0c) hc0qne
  have hsub : ∀ i, r < i → i < M.length → Anc0 M r i := by
    intro i hri hiM
    exact anc_between (anc0_of_par M 2 r (r + L) hr) i (by omega) (by omega)
  have hag := C_dep_agree hM hS I hz h2 hlen hr hq hqr hn hCN
  have hs : (CL M r).Pairwise (· < ·) := (children_sorted M r).filter _
  rw [hT] at hs
  intro d hd
  have hdc0 : d < c0 := (List.pairwise_append.mp hs).2.2 d hd c0 (by simp)
  have hdCL : d ∈ CL M r := by rw [hT]; exact List.mem_append_left _ hd
  have hdcnt : Counted M r d := by simpa using (List.mem_filter.mp hdCL).2
  have hdM := (mem_children (cl_mem_children hdCL)).2
  have hRd := (I.rank r hrM).2.1 d (cl_mem_children hdCL) hdcnt.1 hdcnt.2
  apply (hag d hdM).1
  intro hD
  rcases depS_C2_gen I.rank hpq hqb he2r hpc0 hc0q hsub hup hD hdM with hA | hle | hbig
  · have := hA.le; omega
  · omega
  · omega

#print axioms c2Kids5_of6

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
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAG

/-- **Order preservation of the translation below SRO** from the current residuals (`SeedVFResV3R21`). -/
theorem translation_order_res29
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res28 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hVF21
    (fun M ρ rk C hz h2 => c2Kids5_of6 C.std C.ne (coreW C.S C.I) hz h2 (hK6 M ρ rk C hz h2))
    hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt

/-- **Surjectivity of the translation below SRO** from the current residuals and `EvalFSNZ 2`. -/
theorem translation_surj_res29 (hFS : EvalFSNZ 2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res28 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hVF21
    (fun M ρ rk C hz h2 => c2Kids5_of6 C.std C.ne (coreW C.S C.I) hz h2 (hK6 M ρ rk C hz h2))
    hC2R4 hFD hQNd hSC hCopy hVD hAG hFS hot hvN hlt

end

#print axioms translation_order_res29
#print axioms translation_surj_res29

end Ytosk.V3Main.SeedPF
