import Ytosk.V3C2BumpOne

/-!
**The sibling chain of case C2** (2026-11-20).

`C2ChainPathR9` (and the earlier `C2ChainShape`) is false: in the standard matrix
`(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)`
(`r = 11`, `q = 18`, `c₀ = 12`) the children of `r` are `12, 15, 18`, and `q − 1 = 17` lies below the uncounted child `15`,
not below `c₀`. Measured on 12,298 C2 matrices: when `c₀` is topped, the children of `r` from `c₀` to `q` are
`c₀, c₀ + 3, …, c₀ + 3m = q`, and every block `u` among them has `children(u) = [u + 1]` (its bump child),
`children(u + 1) = [u + 2]`, `upg(u + 2) = u + 3`, `P_1(u) = r` and rows 1 and 2 nonzero (`SibChain`). There the values are
explicit: `v(u) = Ω_{v(u + 3)}` (`v_block`), so `v_M(c₀)` and `v_N(c₀)` are `Ω` iterated over `v_M(q)` and `s′`, a cut
(`sib_cut`), and `C2QCutB` follows directly (`c2QCutB_of_sib`). The leaf `C2ChainPathR10` asks this chain or `C2ChainPathR9`.
-/

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF AQS

/-- One block of the sibling chain at `u` (parent `r` in row 1). -/
def SibBlock (X : Mat) (r u : Nat) : Prop :=
  children X u = [u + 1] ∧ col X (u + 1) = bump X u ∧ children X (u + 1) = [u + 2] ∧
    upg X (u + 2) = some (u + 3) ∧ par X 1 u = some r ∧ entry X 1 u ≠ 0 ∧ entry X 2 u ≠ 0

/-- The children of `r` from `c₀` to `q = c₀ + 3m` form a chain of blocks. -/
def SibChain (M : Mat) (r c0 q : Nat) : Prop :=
  ∃ m, 1 ≤ m ∧ q = c0 + 3 * m ∧ ∀ i, i < m → SibBlock M r (c0 + 3 * i)

/-- The leaf: the sibling chain (when `c₀` is topped), or `C2ChainPathR9`. -/
def C2ChainPathR10 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  (∃ pre c0, CL M r = pre ++ [c0] ∧ SibChain M r c0 q) ∨ C2ChainPathR9 M ρ r L q

/-- **The value at a block**: `v(u) = Ω_{v(u + 3)}`. -/
theorem v_block {X : Mat} {τ : Valn} (hR0 : R0P X) (hZ2 : Z2 X) (hC : Cons X τ) (hG : Good3 X τ)
    {r u : Nat} (hu : u + 3 < X.length) (hb : SibBlock X r u)
    (hvr : τ.v r < τ.v (u + 3)) : τ.v u = psi (τ.v (u + 3)) z z := by
  obtain ⟨hch, hcol, hch1, hup, hp1, he1, he2⟩ := hb
  have ho : τ.o (u + 2) = psi (τ.v (u + 3)) z z := chain_o_upg_next hR0 hZ2 hC hG (by omega) hup
  have hot : isOT (psi (τ.v (u + 3)) z z) = true := by rw [← ho]; exact hG.ot_o _ (by omega)
  have hS : Single (psi (τ.v (u + 3)) z z) := ⟨hot, _, _, rfl⟩
  have hpos : z < τ.v (u + 3) := lt_of_le_of_lt (z_le _) hvr
  have hbt : bumpTerm X τ u (u + 1) = psi (τ.v (u + 3)) z z := by
    unfold bumpTerm
    rw [if_pos hcol, hch1, List.map_singleton, ho, sumN_singleton hS, omega_Om_pos hpos]
  rw [(hC u (by omega)).2]
  unfold vRhs
  rw [if_neg he1, if_neg he2, hch, List.map_singleton, hbt,
    sumN_one_cons_gt hS (one_lt_psi_zz (ne_of_gt hpos)), sumN_singleton hS, omega_Om_pos hpos, hp1]
  show sf (add (τ.v r) (psi (τ.v (u + 3)) z z)) = _
  rw [add_Om_absorb (lt_trans hvr (lt_Om_self _)), sf_ot hot]

/-- **The cut along the sibling chain**, by induction on the number of blocks. -/
theorem sib_cut {M N : Mat} {ρ σ : Valn} (hR0M : R0P M) (hZ2M : Z2 M) (hCM : Cons M ρ) (hGM : Good3 M ρ)
    (hR0N : R0P N) (hZ2N : Z2 N) (hCN : Cons N σ) (hGN : Good3 N σ) {r q : Nat} {s : T}
    (hMlen : q < M.length) (hNlen : q < N.length)
    (hvN : σ.v q = s) (hvr : ρ.v r < s) (hvrN : σ.v r = ρ.v r) (hsa : s < ρ.v q) :
    ∀ m c0, q = c0 + 3 * m → (∀ i, i < m → SibBlock M r (c0 + 3 * i)) →
      (∀ i, i < m → SibBlock N r (c0 + 3 * i)) → 1 ≤ m →
      CutA s (ρ.v q) (ρ.v c0) (σ.v c0) ∧ ρ.v r < σ.v c0 ∧ σ.v c0 < ρ.v c0 := by
  intro m
  induction m with
  | zero => intro c0 _ _ _ h; omega
  | succ m ih =>
    intro c0 hq hbM hbN _
    have hbM0 : SibBlock M r c0 := by simpa using hbM 0 (by omega)
    have hbN0 : SibBlock N r c0 := by simpa using hbN 0 (by omega)
    by_cases hm : m = 0
    · subst hm
      have hq3 : c0 + 3 = q := by omega
      have hvM := v_block hR0M hZ2M hCM hGM (by omega) hbM0 (by rw [hq3]; exact lt_trans hvr hsa)
      have hvN' := v_block hR0N hZ2N hCN hGN (by omega) hbN0 (by rw [hq3, hvrN, hvN]; exact hvr)
      rw [hq3] at hvM hvN'
      rw [hvM, hvN', hvN]
      exact ⟨CutA.here, lt_trans hvr (lt_Om_self _), psi_lt_psi.mpr (Or.inl hsa)⟩
    · have hshift : ∀ i, c0 + 3 * (i + 1) = c0 + 3 + 3 * i := fun i => by omega
      obtain ⟨hc, hlow, hlt⟩ := ih (c0 + 3) (by omega)
        (fun i hi => by have h := hbM (i + 1) (by omega); rwa [hshift i] at h)
        (fun i hi => by have h := hbN (i + 1) (by omega); rwa [hshift i] at h) (by omega)
      have hvM := v_block hR0M hZ2M hCM hGM (by omega) hbM0 (lt_trans hlow hlt)
      have hvN' := v_block hR0N hZ2N hCN hGN (by omega) hbN0 (by rw [hvrN]; exact hlow)
      rw [hvM, hvN']
      exact ⟨CutA.sub hc, lt_trans hlow (lt_Om_self _), psi_lt_psi.mpr (Or.inl hlt)⟩

/-- A block before `x` is a block of `M[n]`. -/
theorem sibBlock_N {M : Mat} {r L q n u : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hn : 2 ≤ n) (hu : u + 3 < r + L) (hb : SibBlock M r u) :
    SibBlock (G2 M r L n) r u := by
  obtain ⟨hch, hcol, hch1, hup, hp1, he1, he2⟩ := hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c2_children_same hlen hr hq hn (by omega)]; exact hch
  · rw [col_gexp_pre hlen (by omega) (show u + 1 < r + L by omega),
      ← bump_take (G2 M r L n) (show u < r + L by omega), gexp_take_x hlen (by omega),
      bump_take M (show u < r + L by omega)]
    exact hcol
  · rw [c2_children_same hlen hr hq hn (by omega)]; exact hch1
  · rw [← upg_take (G2 M r L n) (show u + 2 + 1 < r + L by omega), gexp_take_x hlen (show 1 ≤ n by omega),
      upg_take M (show u + 2 + 1 < r + L by omega)]
    exact hup
  · rw [← par_take (G2 M r L n) 1 u (show u < r + L by omega), gexp_take_x hlen (by omega),
      par_take M 1 u (show u < r + L by omega)]
    exact hp1
  · rw [entry_gexp_pre hlen (by omega) 1 (show u < r + L by omega)]; exact he1
  · rw [entry_gexp_pre hlen (by omega) 2 (show u < r + L by omega)]; exact he2

/-- **`C2QCutB` along the sibling chain.** -/
theorem c2QCutB_of_sib {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q k : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    (hu : upg M (r + L - 1) = some k) {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    (hsib : SibChain M r c0 q) : C2QCutB M ρ r L q := by
  intro n hn σ hCN hGN
  obtain ⟨m, hm1, hqm, hb⟩ := hsib
  have I := coreW C.S C.I
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hx : M.length - 1 = r + L := by omega
  have hexp : expand M n = G2 M r L n := by
    have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
    have he := expand_eq_gexp M n (by omega) hzT (by rw [h2, hx]; exact hr)
    rw [h2, hx] at he
    simpa only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] using he
  have hNstd : Std (G2 M r L n) := by rw [← hexp]; exact Std.exp n C.std
  have hNne : G2 M r L n ≠ SRO := by
    rw [← hexp]
    exact expand_ne_SRO C.std n
  have hXN := (sInvXJ_std hNstd hNne).1
  have hlenN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hprod := Nat.mul_le_mul_right L hn
  have hMN : M.length ≤ (G2 M r L n).length := by rw [hlenN]; omega
  have hbN : ∀ i, i < m → SibBlock (G2 M r L n) r (c0 + 3 * i) := fun i hi =>
    sibBlock_N hlen hr hq hn (by omega) (hb i hi)
  obtain ⟨_, hvr0, _⟩ := ACpF.chain_hK AQS.hK6_holds M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN
  have hvq := vq_eq_gexp C.std C.ne I hz h2 hlen hr hn hCN hq hqr
  have hvr : ρ.v r < qnS M ρ r L q := qnS_gt M ρ r L q
  have hsa : qnS M ρ r L q < ρ.v q := qn_vqlt C.std C.ne I hlen hr hq hqr
  obtain ⟨hcut, _, _⟩ := sib_cut I.r0p I.z2 I.cons I.good hXN.r0p hXN.z2 hCN hGN (by omega) (by omega)
    hvq hvr hvr0 hsa m c0 hqm hb hbN hm1
  have hb0 : SibBlock M r c0 := by simpa using hb 0 (by omega)
  have hbN0 : SibBlock (G2 M r L n) r c0 := by simpa using hbN 0 (by omega)
  have hclM : CL M c0 = [] := by
    apply cl_nil_of_all_bump
    intro c hc
    rw [hb0.1] at hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact hb0.2.1
  have hclN : CL (G2 M r L n) c0 = [] := by
    apply cl_nil_of_all_bump
    intro c hc
    rw [hbN0.1] at hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact hbN0.2.1
  have hc0M : c0 < M.length := by omega
  have hc0N : c0 < (G2 M r L n).length := by omega
  have hoM : ρ.o c0 = psi (ρ.v c0) z z := by
    rw [o_cl_eq I.cons I.good hc0M, hclM]; simp [sumN, spArg]
  have hoN : σ.o c0 = psi (σ.v c0) z z := by
    rw [o_cl_eq hCN hGN hc0N, hclN]; simp [sumN, spArg]
  have hc : CutAN (qnS M ρ r L q) (ρ.v q) (ρ.o c0) (σ.o c0) := by
    rw [hoM, hoN]; exact CutAN.sub hcut
  have hroot := rootSide_of_step C hz h2 hlen hr hq hqr hncl hu hn hCN hGN hCL
    (rootStepSide_of_nil hclM hclN _ _ _ _)
  exact root_cut I.cons I.good hCN hGN hMN (le_of_lt hsa) hCL hroot hc

/-! ## The other case, pointwise: `C2ChainPathR9` gives `C2ChainPathR` at the same matrix -/

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])

include C hz h2 hlen hr hq hqr hncl in
theorem pt_R8_of_R9 (h : C2ChainPathR9 M ρ r L q) : C2ChainPathR8 M ρ r L q := by
  intro n hn σ hCN hGN
  obtain ⟨pre, c0, hCL, hne, hp, hHi⟩ := h n hn σ hCN hGN
  refine ⟨pre, c0, hCL, hne, ?_, hHi⟩
  rcases hp with hp | hb
  · exact hp.toS8
  · exact bumpOne_path C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hb

include C in
theorem pt_R7_of_R8 (h : C2ChainPathR8 M ρ r L q) : C2ChainPathR7 M ρ r L q := by
  intro n hn σ hCN hGN
  obtain ⟨pre, c0, hCL, hne, hp, hHi⟩ := h n hn σ hCN hGN
  have I := coreW C.S C.I
  refine ⟨pre, c0, hCL, hne, chainPathS7_of_S8 I.cons I.good hp, ?_⟩
  intro hnil
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hc := cl_mem_children hcCL
  have hcM := (mem_children hc).2
  have hrM : r < M.length := by have := (mem_children hc).1; omega
  have ho : ρ.o c0 = psi (ρ.v c0) (argT M ρ c0) z := o_cl_eq I.cons I.good hcM
  have hot : isOT (psi (ρ.v c0) (argT M ρ c0) z) = true := by rw [← ho]; exact I.good.ot_o c0 hcM
  have hacc := acc_ge_last I.cons I.good hrM hCL
  rw [ho] at hacc
  exact accLeP_of_hi hot hacc (hHi hnil)

include C hlen hr hq hqr hncl in
theorem pt_R6_of_R7 (hSib3 : HSibColV3) (h : C2ChainPathR7 M ρ r L q) : C2ChainPathR6 M ρ r L q := by
  intro n hn σ hCN hGN
  obtain ⟨pre, c0, hCL, hne, hp, hacc⟩ := h n hn σ hCN hGN
  obtain ⟨hp6, _, harg⟩ := restore_right_C2 C hSib3 hlen hr hq hqr hncl hn hCN hGN hCL hp
  refine ⟨pre, c0, hCL, hne, hp6, ?_⟩
  intro hnil
  have I := coreW C.S C.I
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hcM := (mem_children (cl_mem_children hcCL)).2
  have hqx := par_lt M 0 _ _ hq
  have hcN : c0 < (G2 M r L n).length := by
    have hl : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
    have hprod := Nat.mul_le_mul_right L hn
    have := hp.anc.le
    omega
  have hoM : ρ.o c0 = psi (ρ.v c0) (argT M ρ c0) z := o_cl_eq I.cons I.good hcM
  have hoN : σ.o c0 = psi (σ.v c0) (argT (G2 M r L n) σ c0) z := o_cl_eq hCN hGN hcN
  have hotM : isOT (argT M ρ c0) = true := isOT_arg (by rw [← hoM]; exact I.good.ot_o c0 hcM)
  have hotN : isOT (argT (G2 M r L n) σ c0) = true := isOT_arg (by rw [← hoN]; exact hGN.ot_o c0 hcN)
  have hXM := (sInvXJ_std C.std C.ne).1
  have hW : SibColW M ρ := sibColW_of_U hXM I.cons I.good
    (sibColU_of_3 C.std C.ne I.cons I.rank I.good (hSib3 M ρ rk C.std C.ne I.cons I.rank I.good))
  have ha0 := c0_v_ge_q C.std C.ne I hlen hr hq hqr hncl hW hCL
  have hsa := qn_vqlt C.std C.ne I hlen hr hq hqr
  exact ⟨rightEnd_of_cutERight hsa ha0 hotM hotN (harg hnil), hacc hnil⟩

include C hz h2 hlen hr hq hqr hncl in
theorem pt_R5_of_R6 (hSib3 : HSibColV3) (h : C2ChainPathR6 M ρ r L q) : C2ChainPathR5 M ρ r L q := by
  intro n hn σ hCN hGN
  obtain ⟨pre, c0, hCL, hne, hp, hright⟩ := h n hn σ hCN hGN
  obtain ⟨hp5, _, hcutN⟩ := restore_cut_C2 C hSib3 hlen hr hq hqr hncl hn hCN hGN hCL hp
  refine ⟨pre, c0, hCL, hne, hp5, ?_⟩
  intro hnil
  have I := coreW C.S C.I
  have hv := v_same_on_right_path C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL (Anc0.refl _) hp hnil
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hcM := (mem_children (cl_mem_children hcCL)).2
  have hqx := par_lt M 0 _ _ hq
  have hcN : c0 < (G2 M r L n).length := by
    have hl : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
    have hprod := Nat.mul_le_mul_right L hn
    have := hp.anc.le
    omega
  have hsa : qnS M ρ r L q < ρ.v q := qn_vqlt C.std C.ne I hlen hr hq hqr
  have harg : CutA (qnS M ρ r L q) (ρ.v q) (argT M ρ c0) (argT (G2 M r L n) σ c0) := by
    have hc := hcutN hne
    have hoM : ρ.o c0 = psi (ρ.v c0) (argT M ρ c0) z := o_cl_eq I.cons I.good hcM
    have hoN : σ.o c0 = psi (ρ.v c0) (argT (G2 M r L n) σ c0) z := by
      rw [hv]
      exact o_cl_eq hCN hGN hcN
    rw [hoM, hoN] at hc
    exact cutAN_same_index_arg hsa hc
  have hXM := (sInvXJ_std C.std C.ne).1
  have hW : SibColW M ρ := sibColW_of_U hXM I.cons I.good
    (sibColU_of_3 C.std C.ne I.cons I.rank I.good (hSib3 M ρ rk C.std C.ne I.cons I.rank I.good))
  have hs0 := le_trans hsa.le (c0_v_ge_q C.std C.ne I hlen hr hq hqr hncl hW hCL)
  obtain ⟨hR, hA⟩ := hright hnil
  exact rootStepCore_of_right hs0 hR hA harg

include C hz h2 hlen hr hq hqr hncl in
theorem pt_R4_of_R5 (h : C2ChainPathR5 M ρ r L q) : C2ChainPathR4 M ρ r L q := by
  intro n hn σ hCN hGN
  obtain ⟨pre, c0, hCL, hne, hp, hcore⟩ := h n hn σ hCN hGN
  have hp4 := chainPathS4_of_S5 C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hp
  exact ⟨pre, c0, hCL, hne, hp4, rootStepSide_of_path_core C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hp4 hcore⟩

include C hz h2 hlen hr hq hqr in
theorem pt_R3_of_R4 (h : C2ChainPathR4 M ρ r L q) : C2ChainPathR3 M ρ r L q := by
  intro n hn σ hCN hGN
  obtain ⟨pre, c0, hCL, hne, hp, hstep⟩ := h n hn σ hCN hGN
  exact ⟨pre, c0, hCL, hne, chainPathS3_of_S4 C hz h2 hlen hr hq hqr hn hCN hGN hCL hp, hstep⟩

include C hz h2 hlen hr hq hqr in
theorem pt_R2_of_R3 (h : C2ChainPathR3 M ρ r L q) : C2ChainPathR2 M ρ r L q := by
  intro n hn σ hCN hGN
  obtain ⟨pre, c0, hCL, hne, hp, hstep⟩ := h n hn σ hCN hGN
  exact ⟨pre, c0, hCL, hne, chainPathS2_of_S3 C hz h2 hlen hr hq hqr hn hCN hGN hCL hp, hstep⟩

include C hlen hr hq hqr hncl in
theorem pt_R_of_R2 (hSib3 : HSibColV3) (h : C2ChainPathR2 M ρ r L q) : C2ChainPathR M ρ r L q := by
  intro n hn σ hCN hGN
  obtain ⟨pre, c0, hCL, hne, hp, hstep⟩ := h n hn σ hCN hGN
  exact ⟨pre, c0, hCL, hne, chainPathS_of_S2 C hSib3 hlen hr hq hqr hncl hn hCN hGN hCL hne hp, hstep⟩

end

theorem hCutB_of_R10 (hSib3 : HSibColV3) (h : T2AtV3 (fun M ρ => C2At C2ChainPathR10 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2QCutB M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu
  rcases h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu with ⟨pre, c0, hCL, hsib⟩ | h9
  · exact c2QCutB_of_sib C hz h2 hlen hr hq hqr hncl hu hCL hsib
  · exact c2QCutB_of_pathR C hlen hr hq hqr hncl hu
      (pt_R_of_R2 C hlen hr hq hqr hncl hSib3
        (pt_R2_of_R3 C hz h2 hlen hr hq hqr
          (pt_R3_of_R4 C hz h2 hlen hr hq hqr
            (pt_R4_of_R5 C hz h2 hlen hr hq hqr hncl
              (pt_R5_of_R6 C hz h2 hlen hr hq hqr hncl hSib3
                (pt_R6_of_R7 C hlen hr hq hqr hncl hSib3
                  (pt_R7_of_R8 C
                    (pt_R8_of_R9 C hz h2 hlen hr hq hqr hncl h9))))))))

theorem hVF21_of_R10 (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib3 : HSibColV3)
    (h : T2AtV3 (fun M ρ => C2At C2ChainPathR10 M ρ)) :
    T2AtV3 (fun M ρ => SeedVFResV3R22Q M ρ) := fun M ρ rk C hz h2 =>
  ⟨hC2r_QPF_of_below_cutB hBXU2 hSib3 (hCutB_of_R10 hSib3 h) M ρ rk C hz h2,
   hC2r_QVF_of_below_cutB hBXU2 hSib3 (hCutB_of_R10 hSib3 h) M ρ rk C hz h2⟩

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
    (hC2PathR10 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR10 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR10 hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res61
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res47 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hVF21_of_R10 hBXU2 hSib3 hC2PathR10)
    (AC2.hC2R4_of_cutB (AC2.hCutB_of_R10 hSib3 hC2PathR10)) hInL hP
    hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res71
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res57 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hVF21_of_R10 hBXU2 hSib3 hC2PathR10)
    (AC2.hC2R4_of_cutB (AC2.hCutB_of_R10 hSib3 hC2PathR10)) hInL hP
    hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.AC2.v_block
#print axioms Ytosk.AC2.sib_cut
#print axioms Ytosk.AC2.sibBlock_N
#print axioms Ytosk.AC2.c2QCutB_of_sib
#print axioms Ytosk.AC2.hCutB_of_R10
#print axioms Ytosk.V3Main.SeedPF.translation_order_res61
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res71
