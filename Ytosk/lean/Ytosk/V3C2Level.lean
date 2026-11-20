import Ytosk.V3C2PathSide

/- Counted sources on the selected path are non-bump columns. The anchor
comparison therefore excludes the intermediate column of every bump jump. -/

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF

structure CountSideR2 (M N : Mat) (ρ σ : Valn) (s a0 : T) (a b : Nat) (e : CountLink M N a b) : Prop where
  earlier : e.preM.map ρ.o = e.preN.map σ.o
  step : StepSide s a0 (ρ.v a) (spArg (ρ.v a) z (sumN (e.preM.map ρ.o)))
    (ρ.v b) (argT M ρ b) (σ.v b) (argT N σ b)

inductive ChainPathS2 (M N : Mat) (ρ σ : Valn) (s a0 : T) (k : Nat) : Nat → Prop
  | base : ChainPathS2 M N ρ σ s a0 k k
  | counted {a b} (e : CountLink M N a b) : CountSideR2 M N ρ σ s a0 a b e →
      ChainPathS2 M N ρ σ s a0 k b → ChainPathS2 M N ρ σ s a0 k a
  | bump {a c} (e : BumpLink M N a c) : BumpSideR M N ρ σ s a c e →
      ChainPathS2 M N ρ σ s a0 k c → ChainPathS2 M N ρ σ s a0 k a

theorem ChainPathS2.toPath {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathS2 M N ρ σ s a0 k a) : ChainPath M N k a := by
  induction hp with
  | base => exact .base
  | counted e _ _ ih => exact .counted e ih
  | bump e _ _ ih => exact .bump e ih

theorem ChainPathS2.anc {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathS2 M N ρ σ s a0 k a) : Anc0 M a k := hp.toPath.anc

def C2ChainPathR2 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      ChainPathS2 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∧
      RootStepSide (qnS M ρ r L q) (ρ.v q) (ρ.v r) (spArg (ρ.v r) z (sumN (pre.map ρ.o)))
        (ρ.v c0) (argT M ρ c0) (σ.v c0) (argT (G2 M r L n) σ c0)

theorem anchor_le_nonbump {N : Mat} {τ : Valn} (hC : Cons N τ) (hG : Good3 N τ)
    (hZ2 : Z2 N) (hZ1 : Z1C N) (hR0 : R0P N) (hJ : RowJ N) {r c k : Nat} (hk : k < N.length)
    (hpc : par N 0 c = some r) (hp1c : par N 1 c = some r) (hp1k : par N 1 k = some r)
    (hcol : col N c = (entry N 0 r + 1, entry N 1 k, entry N 2 r + 1)) :
    ∀ a, Anc0 N c a → Anc0 N a k → a ≠ k →
      (∀ p, par N 0 a = some p → col N a ≠ bump N p) → τ.v c ≤ τ.v a := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro hca hak hne hnb
    by_cases hac : a = c
    · subst a; exact le_refl _
    have hrc := anc0_of_par N 0 r c hpc
    have hra := hrc.trans hca
    have hral : r < a := by have := par_lt N 0 c r hpc; have := hca.le; omega
    have hal : a < N.length := by have := hak.le; omega
    have he1 := par1_between hp1k a hak hral
    obtain ⟨m, hm, hrm, harm⟩ := par1_near hra (by omega) (by have := par1_entry_lt hp1k; omega)
    by_cases hmr : m = r
    · subst m
      have he1a : entry N 1 a = entry N 1 k := by
        have hc1 := e1_of_col hcol
        have hbet := par1_between hm c hca (par_lt N 0 c r hpc)
        omega
      have h2a : entry N 2 a = 0 := by
        have h2le := hZ2 a
        by_contra hz
        have h2a : entry N 2 a = 1 := by omega
        obtain ⟨p, hp, hcp⟩ : ∃ p, par N 0 a = some p ∧ Anc0 N c p := by
          cases hca with
          | refl => exact False.elim (hac rfl)
          | step hp hA => exact ⟨_, hp, hA⟩
        have hpa := anc0_of_par N 0 p a hp
        have hral' : r < p := by have := hcp.le; have := par_lt N 0 c r hpc; omega
        have h1p : entry N 1 p = entry N 1 a := by
          have hlo := par1_between hp1k p (hpa.trans hak) hral'
          have hhi := hJ a p (by omega) hp
          omega
        apply hnb p hp
        rw [entry_col N a, hR0 a p hp, ← h1p, h2a]
        rfl
      have ha1 : entry N 1 a ≠ 0 := by have := par1_entry_lt hm; omega
      have hnext0 := hR0 (a + 1) a (child_succ hak hne)
      have hc0a := anc0_e0_lt hca (Ne.symm hac)
      have hup : upg N a = some c := upg_of_anc_target (by have := hak.le; omega) ha1 h2a hm hp1c
        (by rwa [he1a]) hca (Ne.symm hac) (by have := e0_of_col hcol; omega)
      rw [v_upg_eq hC hal ha1 h2a hup (vOpt_ot hG hal)
        (fun j _ _ d hd => hG.ot_o d (mem_children hd).2)]
    · have hma := anc0_of_par N 1 m a hm
      have hml := par_lt N 1 a m hm
      have hcm : c ≤ m := by
        by_contra hn
        have hmc := anc_between hma c (by omega) hca.le
        have := (anc0_par hmc (by omega) hpc).le
        omega
      have hcmA := anc_between hca m hcm hml.le
      have hm2 : entry N 2 m = 0 := by
        have := par1_e2_ne_one hZ1 hm
        have := hZ2 m
        omega
      have hmnb : ∀ p, par N 0 m = some p → col N m ≠ bump N p := by
        intro p hp hb
        have hh := e2_of_col hb
        omega
      exact le_trans (ih m hml hcmA (hma.trans hak) (by have := hak.le; omega) hmnb)
        (v_par1_le hC hG hal (by have := par1_entry_lt hm; omega) hm)


/-- Sibling monotonicity compares c0 with q without any expansion-value hypothesis. -/
theorem c0_v_ge_q {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    (h : SibColW M ρ) {Lc : List Nat} {c0 : Nat} (hCL : CL M r = Lc ++ [c0]) :
    ρ.v q ≤ ρ.v c0 := by
  have hCLT : CL (M.take (r + L)) r = Lc ++ [c0] := by
    rw [← cl_C_any hM hS I hlen hr hq hqr hncl]
    exact hCL
  obtain ⟨hpq, hnqT, _hxb⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hc0CL : c0 ∈ CL (M.take (r + L)) r := by rw [hCLT]; simp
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
        decPColEqU_holds hM hS I hlen hr hq hqr hncl Lc c0 hCLT w w' hw hw' hc0w hww' hw'q hnb
      have hval : ρ.v w' ≤ ρ.v w := h r w w' hw hw' hww'
        (fun e he hwe => by by_contra hn; exact hnb e he ⟨hwe, by omega⟩) hcol.symm
      exact le_trans (ih (q - w') (by omega) w' rfl hw' (by omega) hw'q) hval
  exact key (q - c0) c0 rfl hc0M le_rfl (le_of_lt hc0lq)


/-- The anchor has the same row-1 level and upgrade-target column as q. -/
theorem c2_anchor_facts {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0]) (hend : Anc0 M c0 (q - 1)) :
    par M 1 (q - 1) = some r ∧ par M 1 c0 = some r ∧
    col M c0 = (entry M 0 r + 1, entry M 1 (q - 1), entry M 2 r + 1) := by
  have hqx := par_lt M 0 _ _ hq
  obtain ⟨hpq, _, _⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hcM := cl_mem_children hcCL
  have hpc0 := (mem_children_iff.mp hcM).2
  have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
  have hcq : c0 < q := by have := hend.le; have := (mem_children hcM).1; omega
  have hup := ACpF.c1_upg_pred hM hS I hlen hr hq hqr hncl
  obtain ⟨m, hp1k, hp1q, hcolq, _⟩ := upg_spec hup
  have hmr : m = r := by
    apply anc0_eq_of_e0 (anc0_of_par M 1 m q hp1q) (anc0_of_child hqM)
    have h0 := e0_of_col hcolq
    have h0r := I.r0p q r hpq
    omega
  subst m
  have h1lo := (sInvXJ_std hM hS).1.r1s c0 r hpc0
  have h1hi := par1_between hp1k c0 hend (mem_children hcM).1
  have h1k := par1_entry_lt hp1k
  have h1c : entry M 1 c0 = entry M 1 (q - 1) := by omega
  have hp1c : par M 1 c0 = some r := par1_of_child hpc0 (by omega)
  have hlecol := sib_le_lt I.sd hcM hqM hcq
  have h0c := I.r0p c0 r hpc0
  have h0q := I.r0p q r hpq
  have h1q := e1_of_col hcolq
  have h2q := e2_of_col hcolq
  have h2r : entry M 2 r = 0 := (par2_facts I.z2 (by omega) hr).1
  have h2c : entry M 2 c0 = 1 := by
    change colLe (entry M 0 q, entry M 1 q, entry M 2 q)
      (entry M 0 c0, entry M 1 c0, entry M 2 c0) at hlecol
    unfold colLe at hlecol
    dsimp only at hlecol
    have := I.z2 c0
    omega
  refine ⟨hp1k, hp1c, ?_⟩
  rw [entry_col M c0, h0c, h1c, h2c, h2r]

/-- Every non-bump path column before the endpoint is above the anchor in value. -/
theorem path_v_ge_c0 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {pre : List Nat} {c0 a : Nat} (hCL : CL M r = pre ++ [c0])
    (hca : Anc0 M c0 a) (hak : Anc0 M a (q - 1)) (hne : a ≠ q - 1)
    (hnb : ∀ p, par M 0 a = some p → col M a ≠ bump M p) : ρ.v c0 ≤ ρ.v a := by
  obtain ⟨hpk, hpc, hcol⟩ := c2_anchor_facts hM hS I hlen hr hq hqr hncl hCL (hca.trans hak)
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  exact anchor_le_nonbump I.cons I.good I.z2 I.z1 I.r0p (sInvXJ_std hM hS).2
    (by have := par_lt M 0 _ _ hq; omega) (mem_children_iff.mp (cl_mem_children hcCL)).2
    hpc hpk hcol a hca hak hne hnb

/-- Restore the level field only at the sources of counted edges of the derivation. -/
theorem chainPathS_of_S2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hSib3 : HSibColV3)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (_hn : 2 ≤ n) {σ : Valn}
    (_hCN : Cons (G2 M r L n) σ) (_hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0]) (_hne : c0 ≠ q - 1)
    (hp : ChainPathS2 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0) :
    ChainPathS M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 := by
  have I := coreW C.S C.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std C.std C.ne
  have hW : SibColW M ρ := sibColW_of_U hX I.cons I.good
    (sibColU_of_3 C.std C.ne I.cons I.rank I.good (hSib3 M ρ rk C.std C.ne I.cons I.rank I.good))
  have hcq := c0_v_ge_q C.std C.ne I hlen hr hq hqr hncl hW hCL
  have hs0 : qnS M ρ r L q ≤ ρ.v c0 :=
    le_trans (le_of_lt (qn_vqlt C.std C.ne I hlen hr hq hqr)) hcq
  have restore : ∀ a, ChainPathS2 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) a →
      Anc0 M c0 a → (∀ p, par M 0 a = some p → col M a ≠ bump M p) →
      ChainPathS M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) a := by
    intro a hpath
    induction hpath with
    | base => intro _ _; exact .base
    | @counted a b e hside htail ih =>
      intro hca hnb
      have hbCL : b ∈ CL M a := by rw [e.clM]; simp
      have hb := cl_mem_children hbCL
      have hab := anc0_of_child hb
      have hak := hab.trans htail.anc
      have hane : a ≠ q - 1 := by have := (mem_children hb).1; have := htail.anc.le; omega
      have hval := path_v_ge_c0 C.std C.ne I hlen hr hq hqr hncl hCL hca hak hane hnb
      have hbnb : ∀ p, par M 0 b = some p → col M b ≠ bump M p := by
        intro p hp
        have hpa := (mem_children_iff.mp hb).2
        have heq : p = a := Option.some.inj (hp.symm.trans hpa)
        subst p
        have hcnt : Counted M a b := by simpa using (List.mem_filter.mp hbCL).2
        exact hcnt.1
      exact .counted e ⟨le_trans hs0 hval, hside.earlier, hside.step⟩ (ih (hca.trans hab) hbnb)
    | @bump a c e hside htail ih =>
      intro hca _hnb
      have hac := (anc0_of_child e.childM).trans (anc0_of_child e.kidM)
      have hc2 : entry M 2 c = 0 := by
        by_contra hn
        have hc1 := hJ c e.j hn (mem_children_iff.mp e.kidM).2
        have hj1 := e1_of_col e.bumpM
        have hc0 := (hX.loc.2.2.2 a e.j c e.childM e.bumpM e.kidM (by omega)).1
        exact hn hc0
      have hcnb : ∀ p, par M 0 c = some p → col M c ≠ bump M p := by
        intro p _ hb
        have hh := e2_of_col hb
        omega
      exact .bump e hside (ih (hca.trans hac) hcnb)
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hcnb : ∀ p, par M 0 c0 = some p → col M c0 ≠ bump M p := by
    intro p hp
    have hpr := (mem_children_iff.mp (cl_mem_children hcCL)).2
    have heq : p = r := Option.some.inj (hp.symm.trans hpr)
    subst p
    have hcnt : Counted M r c0 := by simpa using (List.mem_filter.mp hcCL).2
    exact hcnt.1
  exact restore c0 hp (Anc0.refl _) hcnb

/-- Reuses the existing sibling hypothesis; no additional top-level leaf is needed. -/
theorem hC2PathR_of_R2 (hSib3 : HSibColV3)
    (h : T2AtV3 (fun M ρ => C2At C2ChainPathR2 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2ChainPathR M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN
  obtain ⟨pre, c0, hCL, hne, hp, hstep⟩ := h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN
  exact ⟨pre, c0, hCL, hne, chainPathS_of_S2 C hSib3 hlen hr hq hqr hncl hn hCN hGN hCL hne hp, hstep⟩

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
    (hC2PathR2 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR2 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR2 hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res53
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res52 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR_of_R2 hSib3 hC2PathR2) hInL hP hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res63
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res62 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR_of_R2 hSib3 hC2PathR2) hInL hP hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF



#print axioms Ytosk.AC2.anchor_le_nonbump
#print axioms Ytosk.AC2.c0_v_ge_q
#print axioms Ytosk.AC2.c2_anchor_facts
#print axioms Ytosk.AC2.path_v_ge_c0
#print axioms Ytosk.AC2.chainPathS_of_S2
#print axioms Ytosk.AC2.hC2PathR_of_R2
#print axioms Ytosk.V3Main.SeedPF.translation_order_res53
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res63
