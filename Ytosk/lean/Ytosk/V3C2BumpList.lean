import Ytosk.V3C2Earlier

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF AQS

structure BumpSideR2 (M N : Mat) (ρ σ : Valn) (s : T) (a c : Nat) (e : BumpLink M N a c) : Prop where
  grandRet : Retained s (sumN (((children M e.j).dropLast).map ρ.o)) (ρ.o c) (σ.o c)
  grandOmega : OmegaSide (sumN ((children M e.j).map ρ.o)) (sumN ((children N e.j).map σ.o))
  bumpRet : Retained s (sumN (one :: ((children M a).dropLast).map (bumpTerm M ρ a)))
    (omega (sumN ((children M e.j).map ρ.o))) (omega (sumN ((children N e.j).map σ.o)))
  bumpOmega : OmegaSide (sumN (one :: (children M a).map (bumpTerm M ρ a)))
    (sumN (one :: (children N a).map (bumpTerm N σ a)))
  parentAdd : Retained s (vOpt ρ (par M 1 a))
    (omega (sumN (one :: (children M a).map (bumpTerm M ρ a))))
    (omega (sumN (one :: (children N a).map (bumpTerm N σ a))))

inductive ChainPathS4 (M N : Mat) (ρ σ : Valn) (s a0 : T) (k : Nat) : Nat → Prop
  | base : ChainPathS4 M N ρ σ s a0 k k
  | counted {a b} (e : CountLink M N a b) : CountSideR3 M N ρ σ s a0 a b e →
      ChainPathS4 M N ρ σ s a0 k b → ChainPathS4 M N ρ σ s a0 k a
  | bump {a c} (e : BumpLink M N a c) : BumpSideR2 M N ρ σ s a c e →
      ChainPathS4 M N ρ σ s a0 k c → ChainPathS4 M N ρ σ s a0 k a

theorem ChainPathS4.toPath {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathS4 M N ρ σ s a0 k a) : ChainPath M N k a := by
  induction hp with
  | base => exact .base
  | counted e _ _ ih => exact .counted e ih
  | bump e _ _ ih => exact .bump e ih

theorem ChainPathS4.anc {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathS4 M N ρ σ s a0 k a) : Anc0 M a k := hp.toPath.anc

def C2ChainPathR4 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      ChainPathS4 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∧
      RootStepSide (qnS M ρ r L q) (ρ.v q) (ρ.v r) (spArg (ρ.v r) z (sumN (pre.map ρ.o)))
        (ρ.v c0) (argT M ρ c0) (σ.v c0) (argT (G2 M r L n) σ c0)



/-- Expansion adds no children to a column strictly before the last column. -/
theorem c2_children_same {M : Mat} {r L q n i : Nat}
    (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hn : 2 ≤ n) (hi : i < r + L) :
    children (G2 M r L n) i = children M i := by
  have hA := anc0_of_par M 2 r (r + L) hr
  have hrx := par_lt M 2 _ _ hr
  have h0 := anc0_e0_lt hA (by omega)
  exact children_N2g hlen (by omega) hA hq (by omega) hn hi

/-- The unchanged prefixes of the two lists read by a bump jump. -/
theorem bump_prefix_agree {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {n : Nat} (hn : 2 ≤ n) {σ : Valn}
    (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {a c : Nat} (e : BumpLink M (G2 M r L n) a c)
    (hra : r < a) (hck : Anc0 M c (q - 1)) (hrka : rk true a < rk true r) :
    ((children M e.j).dropLast).map σ.o = ((children M e.j).dropLast).map ρ.o ∧
    ((children M a).dropLast).map (bumpTerm M σ a) = ((children M a).dropLast).map (bumpTerm M ρ a) := by
  have I := coreW C.S C.I
  have hpq := par0_q_t2 C.std C.ne I hlen hr hq hqr
  have hqx := par_lt M 0 _ _ hq
  have hpa := (mem_children_iff.mp e.childM).2
  have hpc := (mem_children_iff.mp e.kidM).2
  have haj := (mem_children e.childM).1
  have hjc := (mem_children e.kidM).1
  have haM : a < M.length := by have := (mem_children e.childM).2; omega
  have haq : a < q := by have := hck.le; omega
  have he2a : entry M 2 a = 1 := I.be a e.j e.childM e.bumpM
  have he2j : entry M 2 e.j = 1 := e2_of_col e.bumpM
  have ha1 : entry M 1 a ≠ 0 := by intro h0; have := I.r12 a h0; omega
  have hrkc : ∀ j, j ∈ children M a → col M j = bump M a →
      ∀ d ∈ children M j, rk true d < rk true a := by
    intro j hj hjb d hd
    have h1 := ((I.rank a haM).2.2 ha1).2.2 (by omega) j hj hjb d hd
    have h2 := (I.rank a haM).1
    omega
  have hdesc : ∀ p d, r < p → p < q → Anc0 M p d → d < q := by
    intro p d hrp hpq' hA
    by_contra hn
    have hAq : Anc0 M p q := anc_between hA q (by omega) (by omega)
    have := (anc0_par hAq (by omega) hpq).le
    omega
  have hag := C_dep_agree C.std C.ne I hz h2 hlen hr hq hqr hn hCN
  obtain ⟨Lb, hLb⟩ := ACpF.c1_last_list (children_sorted M a) e.childM e.lastM
  obtain ⟨Kb, hKb⟩ := ACpF.c1_last_list (children_sorted M e.j) e.kidM e.kidLastM
  have hsortI := children_sorted M a
  rw [hLb] at hsortI
  have hsortJ := children_sorted M e.j
  rw [hKb] at hsortJ
  have hLbeq : ∀ d ∈ Lb, bumpTerm M σ a d = bumpTerm M ρ a d := by
    intro d hd
    have hdj : d < e.j := (List.pairwise_append.mp hsortI).2.2 d hd e.j (by simp)
    have hdch : d ∈ children M a := by rw [hLb]; exact List.mem_append_left _ hd
    have hpd := (mem_children_iff.mp hdch).2
    unfold bumpTerm
    by_cases hdb : col M d = bump M a
    · rw [if_pos hdb, if_pos hdb]
      have he2d : entry M 2 d = 1 := e2_of_col hdb
      have hvals : (children M d).map σ.o = (children M d).map ρ.o := by
        apply List.map_congr_left
        intro v hv
        have hpv := (mem_children_iff.mp hv).2
        have hvM := (mem_children hv).2
        apply (hag v hvM).1
        intro hdv
        have hrkv := hrkc d hdch hdb v hv
        have hvq : v < q := hdesc a v hra haq ((anc0_of_child hdch).trans (anc0_of_child hv))
        obtain ⟨_, hKKv, _, _⟩ := c2_chain C.std C.ne I hz h2 hlen hr hq hqr hn hCN hGN
          true v hdv hvq (by omega)
        obtain ⟨t, h1t, htq, hut, hAt, hnAt, _⟩ := hKKv
        by_cases hAd : Anc0 M d t
        · have hp := next_sibling_par0 hpv h1t hAt hnAt hAd
          exact no_next_upg_child_e2 I.r0p I.z2 (mem_children_iff.mpr ⟨by omega, hp⟩) he2d hut
        · have hAdt : Anc0 M d (t - 1) := (anc0_of_child hv).trans hAt
          have hle := later_sibling_ge hpd hpa hdj hAdt
          have hAa : Anc0 M a t := anc_between (anc0_of_child e.childM) t (by have := hAdt.le; have := (mem_children hdch).1; omega) hle
          have hp := next_sibling_par0 hpd h1t hAdt hAd hAa
          exact no_next_upg_child_e2 I.r0p I.z2 (mem_children_iff.mpr ⟨by omega, hp⟩) he2a hut
      rw [hvals]
    · rw [if_neg hdb, if_neg hdb]
  have hKbeq : ∀ d ∈ Kb, σ.o d = ρ.o d := by
    intro d hd
    have hdc : d < c := (List.pairwise_append.mp hsortJ).2.2 d hd c (by simp)
    have hdch : d ∈ children M e.j := by rw [hKb]; exact List.mem_append_left _ hd
    have hpd := (mem_children_iff.mp hdch).2
    have hdM := (mem_children hdch).2
    apply (hag d hdM).1
    intro hdd
    have hrkd := hrkc e.j e.childM e.bumpM d hdch
    obtain ⟨_, hKKd, _, _⟩ := c2_chain C.std C.ne I hz h2 hlen hr hq hqr hn hCN hGN
      true d hdd (by have := hck.le; omega) (by omega)
    obtain ⟨t, h1t, htq, hut, hAt, hnAt, _⟩ := hKKd
    have hle := later_sibling_ge hpd hpc hdc hAt
    have hAj : Anc0 M e.j t := anc_between (anc0_of_child e.kidM) t (by have := hAt.le; have := (mem_children hdch).1; omega) hle
    have hp := next_sibling_par0 hpd h1t hAt hnAt hAj
    exact no_next_upg_child_e2 I.r0p I.z2 (mem_children_iff.mpr ⟨by omega, hp⟩) he2j hut
  constructor
  · rw [hKb]
    simpa using List.map_congr_left hKbeq
  · rw [hLb]
    simpa using List.map_congr_left hLbeq

/-- Restore the list structure and standard-form facts around the two retained sums. -/
theorem bumpSide_of_retained {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {n : Nat} (hn : 2 ≤ n) {σ : Valn}
    (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {a c : Nat} (e : BumpLink M (G2 M r L n) a c)
    (hra : r < a) (hck : Anc0 M c (q - 1)) (hrka : rk true a < rk true r)
    {s : T} (hside : BumpSideR2 M (G2 M r L n) ρ σ s a c e) :
    BumpSideR M (G2 M r L n) ρ σ s a c e := by
  have I := coreW C.S C.I
  have hpq := par0_q_t2 C.std C.ne I hlen hr hq hqr
  have hqx := par_lt M 0 _ _ hq
  have haj := (mem_children e.childM).1
  have hjc := (mem_children e.kidM).1
  have haq : a < q := by have := hck.le; omega
  have hax : a < r + L := by omega
  have hjx : e.j < r + L := by have := hck.le; omega
  have hdesc : ∀ d, Anc0 M a d → d < q := by
    intro d hA
    by_contra hn
    have hAq : Anc0 M a q := anc_between hA q (by omega) (by omega)
    have := (anc0_par hAq (by omega) hpq).le
    omega
  have hchA := c2_children_same hlen hr hq hn hax
  have hchJ := c2_children_same hlen hr hq hn hjx
  have hbt : ∀ d ∈ children M a, bumpTerm (G2 M r L n) σ a d = bumpTerm M σ a d := by
    intro d hd
    have hdq := hdesc d (anc0_of_child hd)
    have hdx : d < r + L := by omega
    have hcol : col (G2 M r L n) d = col M d := col_gexp_pre hlen (by omega) hdx
    have hb : bump (G2 M r L n) a = bump M a := by
      unfold bump
      rw [entry_gexp_pre hlen (show 1 ≤ n by omega) 0 hax,
        entry_gexp_pre hlen (show 1 ≤ n by omega) 1 hax]
    unfold bumpTerm
    rw [hcol, hb, c2_children_same hlen hr hq hn hdx]
  obtain ⟨Lb, hLb⟩ := ACpF.c1_last_list (children_sorted M a) e.childM e.lastM
  obtain ⟨Kb, hKb⟩ := ACpF.c1_last_list (children_sorted M e.j) e.kidM e.kidLastM
  obtain ⟨hKpre, hLpre⟩ := bump_prefix_agree C hz h2 hlen hr hq hqr hn hCN hGN e hra hck hrka
  rw [hKb] at hKpre
  simp only [List.dropLast_append_cons, List.dropLast_singleton, List.append_nil] at hKpre
  rw [hLb] at hLpre
  simp only [List.dropLast_append_cons, List.dropLast_singleton, List.append_nil] at hLpre
  have hNLpre : Lb.map (bumpTerm (G2 M r L n) σ a) = Lb.map (bumpTerm M ρ a) := by
    calc
      _ = Lb.map (bumpTerm M σ a) := List.map_congr_left (fun d hd =>
        hbt d (by rw [hLb]; exact List.mem_append_left _ hd))
      _ = _ := hLpre
  have hgrand : SumTail s ((children M e.j).map ρ.o) ((children (G2 M r L n) e.j).map σ.o) (ρ.o c) (σ.o c) := by
    refine ⟨Kb.map ρ.o, ?_, ?_, ?_, ?_⟩
    · rw [hKb, List.map_append, List.map_singleton]
    · rw [hchJ, hKb, List.map_append, List.map_singleton, hKpre]
    · intro t ht
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
      exact I.good.ot_o d (mem_children (show d ∈ children M e.j by
        rw [hKb]; exact List.mem_append_left _ hd)).2
    · have hh := hside.grandRet
      simpa [hKb] using hh
  have hbM : bumpTerm M ρ a e.j = omega (sumN ((children M e.j).map ρ.o)) := by
    simp only [bumpTerm, if_pos e.bumpM]
  have hbN : bumpTerm (G2 M r L n) σ a e.j = omega (sumN ((children (G2 M r L n) e.j).map σ.o)) := by
    simp only [bumpTerm, if_pos e.bumpN]
  have hbumps : SumTail s (one :: (children M a).map (bumpTerm M ρ a))
      (one :: (children (G2 M r L n) a).map (bumpTerm (G2 M r L n) σ a))
      (omega (sumN ((children M e.j).map ρ.o)))
      (omega (sumN ((children (G2 M r L n) e.j).map σ.o))) := by
    refine ⟨one :: Lb.map (bumpTerm M ρ a), ?_, ?_, ?_, ?_⟩
    · rw [hLb, List.map_append, List.map_singleton, hbM]
      rfl
    · rw [hchA, hLb, List.map_append, List.map_singleton, hNLpre, hbN]
      rfl
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact isOT_one
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
        exact isOT_bumpTerm I.good a d
    · have hh := hside.bumpRet
      simpa [hLb] using hh
  exact ⟨hgrand, hside.grandOmega, hbumps, hside.bumpOmega, hside.parentAdd⟩

theorem chainPathS3_of_S4 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {n : Nat} (hn : 2 ≤ n) {σ : Valn}
    (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    (hp : ChainPathS4 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0) :
    ChainPathS3 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 := by
  have I := coreW C.S C.I
  have restore : ∀ a, ChainPathS4 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) a →
      Anc0 M c0 a → rk true a < rk true r →
      ChainPathS3 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) a := by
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
      exact .counted e hside (ih (hca.trans (anc0_of_child hb)) (by omega))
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
      have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
      have hra : r < a := by have := (mem_children (cl_mem_children hcCL)).1; have := hca.le; omega
      have hfull := bumpSide_of_retained C hz h2 hlen hr hq hqr hn hCN hGN e hra htail.anc hrka hside
      exact .bump e hfull (ih (hca.trans hac) (by omega))
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hc := cl_mem_children hcCL
  have hrM : r < M.length := by have := (mem_children hc).1; have := (mem_children hc).2; omega
  have hcCnt : Counted M r c0 := by simpa using (List.mem_filter.mp hcCL).2
  have hrkc := (I.rank r hrM).2.1 c0 hc hcCnt.1 hcCnt.2
  exact restore c0 hp (Anc0.refl _) hrkc

theorem hC2PathR3_of_R4
    (h : T2AtV3 (fun M ρ => C2At C2ChainPathR4 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2ChainPathR3 M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN
  obtain ⟨pre, c0, hCL, hne, hp, hstep⟩ := h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN
  exact ⟨pre, c0, hCL, hne, chainPathS3_of_S4 C hz h2 hlen hr hq hqr hn hCN hGN hCL hp, hstep⟩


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
    (hC2PathR4 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR4 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR4 hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res55
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res54 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR3_of_R4 hC2PathR4) hInL hP hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res65
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res64 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR3_of_R4 hC2PathR4) hInL hP hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF





#print axioms Ytosk.AC2.c2_children_same
#print axioms Ytosk.AC2.bump_prefix_agree
#print axioms Ytosk.AC2.bumpSide_of_retained
#print axioms Ytosk.AC2.chainPathS3_of_S4
#print axioms Ytosk.AC2.hC2PathR3_of_R4
#print axioms Ytosk.V3Main.SeedPF.translation_order_res55
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res65
