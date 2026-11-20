import Ytosk.V3C2RootSide

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF

/-- The parent value is derived below. The preceding-value equality is retained:
its removal still needs the o-rank bound for every preceding counted child,
and the last-child consequence of ChainK (the local climb in c2_chain). -/
structure CountSideR (M N : Mat) (ρ σ : Valn) (s a0 : T) (a b : Nat) (e : CountLink M N a b) : Prop where
  level : s ≤ ρ.v a
  earlier : e.preM.map ρ.o = e.preN.map σ.o
  step : StepSide s a0 (ρ.v a) (spArg (ρ.v a) z (sumN (e.preM.map ρ.o)))
    (ρ.v b) (argT M ρ b) (σ.v b) (argT N σ b)

structure BumpSideR (M N : Mat) (ρ σ : Valn) (s : T) (a c : Nat) (e : BumpLink M N a c) : Prop where
  grandSum : SumTail s ((children M e.j).map ρ.o) ((children N e.j).map σ.o) (ρ.o c) (σ.o c)
  grandOmega : OmegaSide (sumN ((children M e.j).map ρ.o)) (sumN ((children N e.j).map σ.o))
  bumpSum : SumTail s (one :: (children M a).map (bumpTerm M ρ a))
    (one :: (children N a).map (bumpTerm N σ a))
    (omega (sumN ((children M e.j).map ρ.o))) (omega (sumN ((children N e.j).map σ.o)))
  bumpOmega : OmegaSide (sumN (one :: (children M a).map (bumpTerm M ρ a)))
    (sumN (one :: (children N a).map (bumpTerm N σ a)))
  parentAdd : Retained s (vOpt ρ (par M 1 a))
    (omega (sumN (one :: (children M a).map (bumpTerm M ρ a))))
    (omega (sumN (one :: (children N a).map (bumpTerm N σ a))))

structure ChainSideR (M N : Mat) (ρ σ : Valn) (s a0 : T) (c0 k : Nat) : Prop where
  counted : ∀ a b (e : CountLink M N a b), Anc0 M c0 a → Anc0 M b k → CountSideR M N ρ σ s a0 a b e
  bump : ∀ a c (e : BumpLink M N a c), Anc0 M c0 a → Anc0 M c k → BumpSideR M N ρ σ s a c e

/-- A zero-row-2 descendant has its v-rank strictly below the ancestor's o-rank. -/
theorem v_rank_of_zero {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (I : Inv3W M ρ rk) {r m : Nat} (hm : m < M.length) (hrm : Anc0 M r m)
    (hm2 : entry M 2 m = 0) : rk false m < rk true r := by
  let P := M.take (m + 1)
  have hk : m + 1 ≤ M.length := by omega
  have hR : Rk P rk := rk_take_all I.rank I.r0p I.z2 I.sd I.z1 I.uab (m + 1) hk
  have hd : DepX P m true r := dep_anc_x
    (UAT_take I.r0p I.z2 I.sd I.z1 I.uab (m + 1))
    (Z2_take I.z2 (m + 1)) (R12_take I.r12 (m + 1)) (BumpE2_take I.be (m + 1))
    (by simp [List.length_take]; omega)
    (by simpa [P, entry_take M 2 (show m < m + 1 by omega)] using hm2)
    (WfTerm.anc0_take hrm (by omega))
  have hle := (WfQnL4.depX_rk hR (show m < P.length by simp [P, List.length_take]; omega) hd).2
  have := (I.rank m hm).1
  omega

/-- The row-1 base of a path column is unchanged. -/
theorem chain_base_same {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn}
    (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 a : Nat} (hCL : CL M r = pre ++ [c0])
    (hca : Anc0 M c0 a) (hak : Anc0 M a (q - 1)) :
    vOpt ρ (par M 1 a) = vOpt σ (par (G2 M r L n) 1 a) := by
  have I := coreW C.S C.I
  have hpq := par0_q_t2 C.std C.ne I hlen hr hq hqr
  have hqx := par_lt M 0 _ _ hq
  have hrq := par_lt M 0 _ _ hpq
  have haM : a < M.length := by have := hak.le; omega
  have hax : a < r + L := by have := hak.le; omega
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hrc := anc0_of_child (cl_mem_children hcCL)
  have hra := hrc.trans hca
  have hra' : r < a := by have := (mem_children (cl_mem_children hcCL)).1; have := hca.le; omega
  have hup := ACpF.c1_upg_pred C.std C.ne I hlen hr hq hqr hncl
  obtain ⟨m, hp1k, hp1q, hcol, _⟩ := upg_spec hup
  have hmr : m = r := by
    apply anc0_eq_of_e0 (anc0_of_par M 1 m q hp1q) (anc0_of_par M 0 r q hpq)
    have h0 := congrArg Prod.fst hcol
    have h0r := I.r0p q r hpq
    change entry M 0 q = entry M 0 m + 1 at h0
    omega
  subst m
  have h1ra : entry M 1 r < entry M 1 a := by
    rcases Nat.eq_or_lt_of_le hak.le with he | he
    · subst a; exact (par1_facts hp1k).2.2.1
    · have hb := (par1_facts hp1k).2.2.2 a hra hak (by omega) (by omega)
      have hlt := (par1_facts hp1k).2.2.1
      omega
  obtain ⟨m, hm, hrm, hArm⟩ := par1_near hra (by omega) h1ra
  have hmM : m < M.length := by have := par_lt M 1 a m hm; omega
  have hmq : m < q := by have := par_lt M 1 a m hm; have := hak.le; omega
  have hm2 : entry M 2 m = 0 := by
    have := par1_e2_ne_one I.z1 hm
    have := I.z2 m
    omega
  have hrk := v_rank_of_zero I hmM hArm hm2
  have hnd : ¬ DepS M (SC2 M q r) false m := by
    intro hd
    have ht := (AQS.c2_chain C.std C.ne I hz h2 hlen hr hq hqr hn hCN hGN false m hd hmq hrk).2.2.1 rfl
    obtain ⟨d, hd, hda⟩ := anc0_child (anc0_of_par M 1 m a hm) (by have := par_lt M 1 a m hm; omega)
    have hdM : d ∈ children M m := mem_children_iff.mpr ⟨by have := hda.le; omega, hd⟩
    obtain ⟨d, hd, hda⟩ := anc0_child (anc0_of_par M 1 m a hm) (by have := par_lt M 1 a m hm; omega)
    have hdM : d ∈ children M m := mem_children_iff.mpr ⟨by have := hda.le; omega, hd⟩
    exact par1_e2_ne_one I.z1 hm (AQS.e2_of_topped_child I.be hdM ht.2)
  have hv := (C_dep_agree C.std C.ne I hz h2 hlen hr hq hqr hn hCN m hmM).2 hnd
  have hpN : par (G2 M r L n) 1 a = par M 1 a := by
    rw [← par_take (G2 M r L n) 1 a hax, gexp_take_x hlen (by omega), par_take M 1 a hax]
  rw [hpN, hm]
  exact hv.symm

/-- The v-call of a non-bump descendant is read before its ancestor's o-call. -/
theorem v_rank_of_nonbump {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (I : Inv3W M ρ rk) {r a p : Nat} (ha : a < M.length) (hra : Anc0 M r a)
    (hra' : r < a) (hp : par M 0 a = some p) (hnb : col M a ≠ bump M p) :
    rk false a < rk true r := by
  let P := M.take (a + 1)
  have hk : a + 1 ≤ M.length := by omega
  have hR : Rk P rk := rk_take_all I.rank I.r0p I.z2 I.sd I.z1 I.uab (a + 1) hk
  have hU := UAT_take I.r0p I.z2 I.sd I.z1 I.uab (a + 1)
  have hZ := Z2_take I.z2 (a + 1)
  have h12 := R12_take I.r12 (a + 1)
  have hBE := BumpE2_take I.be (a + 1)
  have hlenP : P.length = a + 1 := by simp [P, List.length_take]; omega
  have haP : a < P.length := by simp [P, List.length_take]; omega
  by_cases hUap : isUpg P a = true
  · have htop : topped P a = true := by
      rw [topped, children_last_nil (show a + 1 = P.length by simp [P, List.length_take]; omega)]
      rfl
    have hup := topped_upgrade_pred hU hUap htop
    have hpa : a - 1 + 1 = a := by omega
    have hsource : a - 1 < P.length := by omega
    obtain ⟨h1, h2⟩ := upg_e12 hup
    change entry P 2 (a - 1) ≠ 1 at h2
    have h2z : entry P 2 (a - 1) = 0 := by have hz : entry P 2 (a - 1) ≤ 1 := hZ (a - 1); omega
    have hv := ((hR (a - 1) hsource).2.2 h1).2.1 h2z a hup
    have ho := (hR (a - 1) hsource).1
    have hPR : Rk (P.take a) rk := rk_take_all hR
      (R0P_take I.r0p (a + 1)) hZ (SibDec_take I.sd (a + 1))
      (Z1C_take I.z1 (a + 1)) (UAB_take I.uab (a + 1)) a (by omega)
    have hd : DepX (P.take a) (a - 1) true r := dep_anc_x
      (UAT_take (R0P_take I.r0p (a + 1)) hZ (SibDec_take I.sd (a + 1))
        (Z1C_take I.z1 (a + 1)) (UAB_take I.uab (a + 1)) a)
      (Z2_take hZ a) (R12_take h12 a) (BumpE2_take hBE a)
      (by simp [List.length_take]; omega)
      (by rw [entry_take P 2 (show a - 1 < a by omega)]; exact h2z)
      (WfTerm.anc0_take (WfTerm.anc0_take (anc_between hra (a - 1) (by omega) (by omega)) (by omega)) (by omega))
    have hle := (WfQnL4.depX_rk hPR (show a - 1 < (P.take a).length by simp [List.length_take]; omega) hd).2
    omega
  · have hxn : ∀ t, ((∃ j, par P 0 t = some j ∧ col P t = bump P j) ∨ isUpg P t = true) → t ≠ a := by
      intro t ht he; subst t
      rcases ht with ⟨j, hj, hb⟩ | hu
      · rw [par_take M 0 a (by omega)] at hj
        have hjp : j = p := Option.some.inj (hj.symm.trans hp)
        subst j
        have hpl := par_lt M 0 a p hp
        exact hnb (by simpa [P, col_take M (show a < a + 1 by omega), bump_take M (show p < a + 1 by omega)] using hb)
      · exact hUap hu
    have hd := dep_anc_xG hU hZ h12 hBE
      (show a + 1 = P.length by simp [P, List.length_take]; omega) hxn (WfTerm.anc0_take hra (by omega))
    have hle := (WfQnL4.depX_rk hR haP hd).2
    have := (I.rank a ha).1
    omega

/-- At a counted link on the cut path the parent subscript is unchanged. -/
theorem count_v_same {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn}
    (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 a b : Nat} (hCL : CL M r = pre ++ [c0])
    (hca : Anc0 M c0 a) (hbk : Anc0 M b (q - 1)) (e : CountLink M (G2 M r L n) a b) :
    ρ.v a = σ.v a := by
  have I := coreW C.S C.I
  have hbCL : b ∈ CL M a := by rw [e.clM]; simp
  have hb := cl_mem_children hbCL
  have hab := anc0_of_child hb
  have hak := hab.trans hbk
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hra := (anc0_of_child (cl_mem_children hcCL)).trans hca
  have hra' : r < a := by have := (mem_children (cl_mem_children hcCL)).1; have := hca.le; omega
  have hqx := par_lt M 0 _ _ hq
  have hab' := (mem_children hb).1
  have haM : a < M.length := by have := hbk.le; omega
  have haq : a < q := by have := hbk.le; omega
  have hax : a + 1 < r + L := by have := hbk.le; omega
  have hp : ∃ p, par M 0 a = some p := by
    cases hra with
    | refl => omega
    | step hp _ => exact ⟨_, hp⟩
  obtain ⟨p, hp⟩ := hp
  by_cases hba : col M a = bump M p
  · obtain ⟨hX, hJ⟩ := sInvXJ_std C.std C.ne
    have hchild : a ∈ children M p := mem_children_iff.mpr ⟨haM, hp⟩
    have hnotb : ∀ j ∈ children M a, col M j ≠ bump M a := by
      intro j hj hjb
      have he2j : entry M 2 j = 1 := e2_of_col hjb
      have he1j : entry M 1 j = entry M 1 a := e1_of_col hjb
      have he1a : entry M 1 a = entry M 1 p := e1_of_col hba
      have he2z := (hX.loc.2.2.2 p a j hchild hba hj (by omega)).1
      omega
    have hmaps : (children M a).map (bumpTerm M ρ a) = (children M a).map (bumpTerm M σ a) := by
      apply List.map_congr_left
      intro j hj
      simp only [bumpTerm, if_neg (hnotb j hj)]
    have hpN : par (G2 M r L n) 1 a = par M 1 a := by
      rw [← par_take (G2 M r L n) 1 a (show a < r + L by omega), gexp_take_x hlen (show 1 ≤ n by omega), par_take M 1 a (show a < r + L by omega)]
    have hbase := chain_base_same C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hca hak
    rw [hpN] at hbase
    have haN : a < (G2 M r L n).length := by
      have hl : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
      have hprod := Nat.mul_le_mul_right L hn
      omega
    have hEv : σ.v a = vRhs M σ a := by
      rw [(hCN a haN).2]
      exact AQS.vRhs_N_eq C.std C.ne I hz h2 hlen hr hq hqr hn σ hax (by omega)
    rw [(I.cons a haM).2, hEv]
    unfold vRhs
    by_cases h1 : entry M 1 a = 0
    · rw [if_pos h1, if_pos h1]
    · have h2a : entry M 2 a ≠ 0 := by have := e2_of_col hba; omega
      rw [if_neg h1, if_neg h1, if_neg h2a, if_neg h2a, hbase, hmaps]
  · have hrk := v_rank_of_nonbump I haM hra hra' hp hba
    apply Eq.symm
    apply (C_dep_agree C.std C.ne I hz h2 hlen hr hq hqr hn hCN a haM).2
    intro hd
    have ht := (AQS.c2_chain C.std C.ne I hz h2 hlen hr hq hqr hn hCN hGN false a hd haq hrk).2.2.1 rfl
    have hnclA := AQS.cl_nil_of_topped I.r0p I.z2 I.sd I.z1 I.be ht.2
    rw [hnclA] at hbCL
    simp at hbCL

def C2ChainSidesR2 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∀ pre c0, CL M r = pre ++ [c0] →
      ChainSideR M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) c0 (q - 1) ∧
      RootStepSide (qnS M ρ r L q) (ρ.v q) (ρ.v r) (spArg (ρ.v r) z (sumN (pre.map ρ.o)))
        (ρ.v c0) (argT M ρ c0) (σ.v c0) (argT (G2 M r L n) σ c0)

/-- The old and new lists preceding the last counted child coincide. -/
theorem count_prefix_same {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {n : Nat} (hn : 2 ≤ n)
    {c0 a b : Nat} {pre : List Nat} (hCL : CL M r = pre ++ [c0])
    (hca : Anc0 M c0 a) (hbk : Anc0 M b (q - 1)) (e : CountLink M (G2 M r L n) a b) :
    e.preN = e.preM := by
  have hbCL : b ∈ CL M a := by rw [e.clM]; simp
  have hab := (mem_children (cl_mem_children hbCL)).1
  have hqx := par_lt M 0 _ _ hq
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hrc := (mem_children (cl_mem_children hcCL)).1
  have hrlt : r < a := by have := hca.le; omega
  have heq := C_cl_eq C.std C.ne (coreW C.S C.I) hz h2 hlen hr hq hqr hn
    (show a < r + L by have := hbk.le; omega) (by omega) (by have := hbk.le; omega)
  rw [e.clM, e.clN] at heq
  exact List.append_cancel_right heq

theorem chainSide_of_R {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q k : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    (_hu : upg M (r + L - 1) = some k) {n : Nat} (hn : 2 ≤ n) {σ : Valn}
    (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    (hR : ChainSideR M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) c0 (q - 1)) :
    ChainSide M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) c0 (q - 1) := by
  constructor
  · intro a b e hca hbk
    have h := hR.counted a b e hca hbk
    exact ⟨count_v_same C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hca hbk e,
      h.level, h.earlier, h.step⟩
  · intro a c e hca hck
    have h := hR.bump a c e hca hck
    have hak := ((anc0_of_child e.childM).trans (anc0_of_child e.kidM)).trans hck
    exact ⟨chain_base_same C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hca hak,
      h.grandSum, h.grandOmega, h.bumpSum, h.bumpOmega, h.parentAdd⟩

theorem hC2SideR_of_R2
    (hR : T2AtV3 (fun M ρ => C2At C2ChainSidesR2 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2ChainSidesR M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN pre c0 hCL
  obtain ⟨hchain, hstep⟩ := hR M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN pre c0 hCL
  exact ⟨chainSide_of_R C hz h2 hlen hr hq hqr hncl hu hn hCN hGN hCL hchain, hstep⟩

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
    (hC2Path : T2AtV3 (fun M ρ => AC2.C2At (fun M _ r L q => AC2.C2ChainShape M r L q) M ρ))
    (hC2SideR2 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainSidesR2 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2Path hC2SideR2 hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res51
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res50 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hC2Path (AC2.hC2SideR_of_R2 hC2SideR2) hInL hP
    hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res61
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res60 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hC2Path (AC2.hC2SideR_of_R2 hC2SideR2) hInL hP
    hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF


#print axioms Ytosk.AC2.chainSide_of_R
#print axioms Ytosk.AC2.hC2SideR_of_R2
#print axioms Ytosk.V3Main.SeedPF.translation_order_res51
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res61
