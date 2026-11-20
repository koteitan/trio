import Ytosk.V3C2Level

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF AQS

structure CountSideR3 (M N : Mat) (ρ σ : Valn) (s a0 : T) (a b : Nat) (e : CountLink M N a b) : Prop where
  step : StepSide s a0 (ρ.v a) (spArg (ρ.v a) z (sumN (e.preM.map ρ.o)))
    (ρ.v b) (argT M ρ b) (σ.v b) (argT N σ b)

inductive ChainPathS3 (M N : Mat) (ρ σ : Valn) (s a0 : T) (k : Nat) : Nat → Prop
  | base : ChainPathS3 M N ρ σ s a0 k k
  | counted {a b} (e : CountLink M N a b) : CountSideR3 M N ρ σ s a0 a b e →
      ChainPathS3 M N ρ σ s a0 k b → ChainPathS3 M N ρ σ s a0 k a
  | bump {a c} (e : BumpLink M N a c) : BumpSideR M N ρ σ s a c e →
      ChainPathS3 M N ρ σ s a0 k c → ChainPathS3 M N ρ σ s a0 k a

theorem ChainPathS3.toPath {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathS3 M N ρ σ s a0 k a) : ChainPath M N k a := by
  induction hp with
  | base => exact .base
  | counted e _ _ ih => exact .counted e ih
  | bump e _ _ ih => exact .bump e ih

theorem ChainPathS3.anc {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathS3 M N ρ σ s a0 k a) : Anc0 M a k := hp.toPath.anc

def C2ChainPathR3 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      ChainPathS3 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∧
      RootStepSide (qnS M ρ r L q) (ρ.v q) (ρ.v r) (spArg (ρ.v r) z (sumN (pre.map ρ.o)))
        (ρ.v c0) (argT M ρ c0) (σ.v c0) (argT (G2 M r L n) σ c0)


/-- A changed child's upgrade chain excludes every later counted sibling. -/
theorem chainK_after {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {n : Nat} (hn : 2 ≤ n) {σ : Valn}
    (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {i d : Nat} (hir : i ≠ r) (hrki : rk true i < rk true r)
    (hpd : par M 0 d = some i) (hrkd : rk true d < rk true i)
    (hKd : ChainK M (SC2 M q r) rk q true d) :
    ∀ b ∈ children M i, d < b → ¬ Counted M i b := by
  have I := coreW C.S C.I
  have hpq := par0_q_t2 C.std C.ne I hlen hr hq hqr
  have hqx := par_lt M 0 _ _ hq
  have base : ∀ c t, par M 0 c = some i → 1 ≤ t → t ≤ q → upg M (t - 1) = some t →
      Anc0 M c (t - 1) → ¬ Anc0 M c t →
      (t = q ∨ (DepS M (SC2 M q r) false t ∧ rk false t < rk true i)) → ¬ Anc0 M i t →
      ChainK M (SC2 M q r) rk q true i ∧ ∀ c' ∈ children M i, c < c' → ¬ Counted M i c' := by
    intro c t hpc h1t htq hut hAt hnAt hcase hA
    have hAic : Anc0 M i (t - 1) := Anc0.trans (Anc0.step hpc (Anc0.refl i)) hAt
    refine ⟨⟨t, h1t, htq, hut, hAic, hA, hcase⟩, ?_⟩
    intro c' hc' hcc' _
    have hpc' := (mem_children_iff.mp hc').2
    have h1 := later_sibling_ge hpc hpc' hcc' hAt
    have h2' := desc_lt_end hAic hA h1t (anc0_of_child hc')
    omega
  have climb : ∀ m c t, q - t ≤ m → par M 0 c = some i → 1 ≤ t → t ≤ q → upg M (t - 1) = some t →
      Anc0 M c (t - 1) → ¬ Anc0 M c t →
      (t = q ∨ (DepS M (SC2 M q r) false t ∧ rk false t < rk true i)) →
      ChainK M (SC2 M q r) rk q true i ∧ ∀ c' ∈ children M i, c < c' → ¬ Counted M i c' := by
    intro m
    induction m with
    | zero =>
      intro c t hm hpc h1t htq hut hAt hnAt hcase
      apply base c t hpc h1t htq hut hAt hnAt hcase
      intro hA
      have hp := next_sibling_par0 hpc h1t hAt hnAt hA
      have htq' : t = q := by omega
      rw [htq', hpq] at hp
      exact hir (Option.some.inj hp).symm
    | succ m ihm =>
      intro c t hm hpc h1t htq hut hAt hnAt hcase
      by_cases hA : Anc0 M i t
      · have hpt := next_sibling_par0 hpc h1t hAt hnAt hA
        have htq' : t ≠ q := by
          intro e; rw [e, hpq] at hpt
          exact hir (Option.some.inj hpt).symm
        rcases hcase with e | ⟨hdt, hrt⟩
        · exact absurd e htq'
        obtain ⟨_, hKKt, hvt, _⟩ := c2_chain C.std C.ne I hz h2 hlen hr hq hqr hn hCN hGN false t hdt (by omega) (by omega)
        obtain ⟨_, htop⟩ := hvt rfl
        obtain ⟨t2, h1t2, ht2q, hut2, hAt2, hnAt2, hcase2⟩ := hKKt
        have htt2 := hAt2.le
        obtain ⟨hKK, haft⟩ := ihm t t2 (by omega) hpt h1t2 ht2q hut2 hAt2 hnAt2
          (hcase2.imp id (fun ⟨hd, hr'⟩ => ⟨hd, by omega⟩))
        refine ⟨hKK, ?_⟩
        intro c' hc' hcc' hcnt
        have hpc' := (mem_children_iff.mp hc').2
        have h1 := later_sibling_ge hpc hpc' hcc' hAt
        rcases Nat.eq_or_lt_of_le h1 with e | hlt
        · have hisU : isUpg M t = true := by
            unfold isUpg
            rw [List.any_eq_true]
            exact ⟨t - 1, List.mem_range.mpr (by omega), by simp [hut]⟩
          rw [← e] at hcnt
          exact hcnt.2 ⟨hisU, htop⟩
        · exact haft c' hc' hlt hcnt
      · exact base c t hpc h1t htq hut hAt hnAt hcase hA
  obtain ⟨t, h1t, htq, hut, hAt, hnAt, hcase⟩ := hKd
  exact (climb (q - t) d t (le_refl _) hpd h1t htq hut hAt hnAt
    (hcase.imp id (fun ⟨hd, hr'⟩ => ⟨hd, by omega⟩))).2

/-- Every counted value before the path child is outside the changed-call closure. -/
theorem count_earlier {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {n : Nat} (hn : 2 ≤ n) {σ : Valn}
    (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 a b : Nat} (hCL : CL M r = pre ++ [c0])
    (hca : Anc0 M c0 a) (hbk : Anc0 M b (q - 1)) (e : CountLink M (G2 M r L n) a b)
    (hrka : rk true a < rk true r) : e.preM.map ρ.o = e.preN.map σ.o := by
  have I := coreW C.S C.I
  have hpre := count_prefix_same C hz h2 hlen hr hq hqr hn hCL hca hbk e
  rw [hpre]
  have hbCL : b ∈ CL M a := by rw [e.clM]; simp
  have hb := cl_mem_children hbCL
  have haM : a < M.length := by have := (mem_children hb).1; have := (mem_children hb).2; omega
  have hbCnt : Counted M a b := by simpa using (List.mem_filter.mp hbCL).2
  have hsorted : (CL M a).Pairwise (· < ·) := (children_sorted M a).filter _
  rw [e.clM] at hsorted
  apply List.map_congr_left
  intro d hd
  have hdCL : d ∈ CL M a := by rw [e.clM]; exact List.mem_append_left _ hd
  have hdChild := cl_mem_children hdCL
  have hdM := (mem_children hdChild).2
  have hdCnt : Counted M a d := by simpa using (List.mem_filter.mp hdCL).2
  have hdb : d < b := (List.pairwise_append.mp hsorted).2.2 d hd b (by simp)
  have hdq : d < q := by have := hbk.le; omega
  have hrkd := (I.rank a haM).2.1 d hdChild hdCnt.1 hdCnt.2
  apply ((C_dep_agree C.std C.ne I hz h2 hlen hr hq hqr hn hCN d hdM).1 ?_).symm
  intro hdd
  obtain ⟨_, hKd, _, _⟩ := c2_chain C.std C.ne I hz h2 hlen hr hq hqr hn hCN hGN
    true d hdd hdq (by omega)
  have hafter := chainK_after C hz h2 hlen hr hq hqr hn hCN hGN
    (i := a) (d := d) (by intro he; subst a; omega) hrka (mem_children_iff.mp hdChild).2 hrkd hKd
  exact hafter b hb hdb hbCnt

theorem chainPathS2_of_S3 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {n : Nat} (hn : 2 ≤ n) {σ : Valn}
    (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    (hp : ChainPathS3 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0) :
    ChainPathS2 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 := by
  have I := coreW C.S C.I
  have restore : ∀ a, ChainPathS3 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) a →
      Anc0 M c0 a → rk true a < rk true r →
      ChainPathS2 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) a := by
    intro a hpath
    induction hpath with
    | base => intro _ _; exact .base
    | @counted a b e hside htail ih =>
      intro hca hrka
      have hbCL : b ∈ CL M a := by rw [e.clM]; simp
      have hb := cl_mem_children hbCL
      have haM : a < M.length := by have := (mem_children hb).1; have := (mem_children hb).2; omega
      have hbCnt : Counted M a b := by simpa using (List.mem_filter.mp hbCL).2
      have hrkb := (I.rank a haM).2.1 b hb hbCnt.1 hbCnt.2
      exact .counted e ⟨count_earlier C hz h2 hlen hr hq hqr hn hCN hGN hCL hca htail.anc e hrka, hside.step⟩
        (ih (hca.trans (anc0_of_child hb)) (by omega))
    | @bump a c e hside htail ih =>
      intro hca hrka
      have hac := (anc0_of_child e.childM).trans (anc0_of_child e.kidM)
      have haM : a < M.length := by
        have := (mem_children e.childM).1
        have := (mem_children e.childM).2
        omega
      have ha2 : entry M 2 a ≠ 0 := by
        have := I.be a e.j e.childM e.bumpM
        omega
      have ha1 : entry M 1 a ≠ 0 := by
        intro h0
        exact ha2 (I.r12 a h0)
      have hrkc := ((I.rank a haM).2.2 ha1).2.2 ha2 e.j e.childM e.bumpM c e.kidM
      have hrkva := (I.rank a haM).1
      exact .bump e hside (ih (hca.trans hac) (by omega))
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hc := cl_mem_children hcCL
  have hrM : r < M.length := by have := (mem_children hc).1; have := (mem_children hc).2; omega
  have hcCnt : Counted M r c0 := by simpa using (List.mem_filter.mp hcCL).2
  have hrkc := (I.rank r hrM).2.1 c0 hc hcCnt.1 hcCnt.2
  exact restore c0 hp (Anc0.refl _) hrkc

theorem hC2PathR2_of_R3
    (h : T2AtV3 (fun M ρ => C2At C2ChainPathR3 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2ChainPathR2 M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN
  obtain ⟨pre, c0, hCL, hne, hp, hstep⟩ := h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN
  exact ⟨pre, c0, hCL, hne, chainPathS2_of_S3 C hz h2 hlen hr hq hqr hn hCN hGN hCL hp, hstep⟩

end Ytosk.AC2

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G ACpF

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hC2PathR3 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR3 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR3 hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res54
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res53 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR2_of_R3 hC2PathR3) hInL hP hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res64
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res63 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR2_of_R3 hC2PathR3) hInL hP hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF




#print axioms Ytosk.AC2.chainK_after
#print axioms Ytosk.AC2.count_earlier
#print axioms Ytosk.AC2.chainPathS2_of_S3
#print axioms Ytosk.AC2.hC2PathR2_of_R3
#print axioms Ytosk.V3Main.SeedPF.translation_order_res54
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res64
