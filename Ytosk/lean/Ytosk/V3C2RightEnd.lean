import Ytosk.V3C2StepCore

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF

/-- A cut at the actual end, with no discarded argument or remainder. -/
inductive CutE (s a0 : T) : T → T → Prop
  | here : CutE s a0 (psi a0 z z) (psi s z z)
  | sub {a t : T} : CutE s a0 a t → CutE s a0 (psi a z z) (psi t z z)
  | arg {a x t : T} : le s a = true → CutE s a0 x t → CutE s a0 (psi a x z) (psi a t z)
  | rest {a x c t : T} : le s a = true → CutE s a0 c t → CutE s a0 (psi a x c) (psi a x t)

theorem CutE.toA {s a0 y y' : T} (h : CutE s a0 y y') : CutA s a0 y y' := by
  induction h with
  | here => exact .here
  | sub _ ih => exact .sub ih
  | arg hs _ ih => exact .arg hs ih
  | rest hs _ ih => exact .rest hs ih

theorem CutE.strict {s a0 y y' : T} (h : CutE s a0 y y') (hsa : s < a0) : y' < y :=
  cutA_strict hsa h.toA

theorem cutE_prefix {s a0 y y' : T} (hc : CutE s a0 y y') :
    ∀ P, (∀ q ∈ summands P, s ≤ lev q) → CutE s a0 (app P y) (app P y')
  | z, _ => hc
  | psi a x c, hP => by
    have hsa : s ≤ a := hP (psi a x z) (by simp [summands])
    apply CutE.rest ((le_bool_iff _ _).mpr hsa)
    exact cutE_prefix hc c (fun q hq => hP q (by simp [summands, hq]))

theorem cutE_add_retained {s a0 y y' V P : T} (hc : CutE s a0 y y')
    (hM : add V y = app P y) (hN : add V y' = app P y')
    (hheads : ∀ q ∈ summands P, s ≤ lev q) : CutE s a0 (add V y) (add V y') := by
  rw [hM, hN]
  exact cutE_prefix hc P hheads

theorem cutE_sum_of_tail {s a0 y y' : T} {xs xs' : List T}
    (hot : isOT y = true) (hot' : isOT y' = true) (hc : CutE s a0 y y')
    (hside : SumTail s xs xs' y y') : CutE s a0 (sumN xs) (sumN xs') := by
  obtain ⟨l, rfl, rfl, hl, P, hP, hP', hheads⟩ := hside
  rw [sumN_snoc, sumN_snoc, sf_ot (isOT_add (isOT_sumN _ hl) hot),
    sf_ot (isOT_add (isOT_sumN _ hl) hot')]
  exact cutE_add_retained hc hP hP' hheads

theorem cutE_add_last {s a0 sb y sb' y' acc : T} (hsa : s ≤ a0)
    (hc : CutE s a0 (psi sb y z) (psi sb' y' z))
    (hacc : ∀ q ∈ summands acc, psi sb y z ≤ q) :
    CutE s a0 (add acc (psi sb y z)) (add acc (psi sb' y' z)) := by
  rw [add_eq_app_of_ge ⟨sb, y, rfl⟩ acc hacc,
    add_eq_app_of_ge ⟨sb', y', rfl⟩ acc (fun q hq => le_trans (cutA_le hsa hc.toA) (hacc q hq))]
  exact cutE_prefix hc acc (cutA_acc_heads hsa hc.toA hacc)

theorem cutE_step_nontrigger {s a0 va sb y sb' y' acc : T} (hsa : s ≤ a0)
    (hc : CutE s a0 (psi sb y z) (psi sb' y' z))
    (hacc : ∀ q ∈ summands acc, psi sb y z ≤ q)
    (htr : ¬ Trigger va acc sb y) (htr' : ¬ Trigger va acc sb' y') :
    CutE s a0 (step va acc sb y z) (step va acc sb' y' z) := by
  rw [step, if_neg htr, step, if_neg htr']
  exact cutE_add_last hsa hc hacc

theorem cutE_H_low {s a0 sb y sb' y' : T}
    (hot : isOT (psi sb y z) = true) (hot' : isOT (psi sb' y' z) = true)
    (hc : CutE s a0 (psi sb y z) (psi sb' y' z))
    (hlo : (split y (psi (succ sb) z z)).2 ≠ z)
    (hlo' : (split y' (psi (succ sb') z z)).2 ≠ z)
    (hhi : (split y (psi (succ sb) z z)).1 = (split y' (psi (succ sb') z z)).1)
    (hheads : ∀ q ∈ summands (split y (psi (succ sb) z z)).1, s ≤ lev q) :
    CutE s a0 (H sb y) (H sb' y') := by
  rw [H_eq hot, H_eq hot', if_neg hlo, if_neg hlo', ← hhi]
  exact cutE_prefix hc _ hheads

theorem cutE_H_high {s a0 sb y sb' y' : T}
    (hot : isOT (psi sb y z) = true) (hot' : isOT (psi sb' y' z) = true)
    (hc : CutE s a0 y y')
    (hlo : (split y (psi (succ sb) z z)).2 = z)
    (hlo' : (split y' (psi (succ sb') z z)).2 = z) : CutE s a0 (H sb y) (H sb' y') := by
  have he := split_app (psi (succ sb) z z) y
  have he' := split_app (psi (succ sb') z z) y'
  rw [hlo, app_z_right] at he
  rw [hlo', app_z_right] at he'
  rw [H_eq hot, H_eq hot', if_pos hlo, if_pos hlo', app_z_right, app_z_right, he, he']
  exact hc

/-- Omega preserves end cuts under the existing split-side condition. -/
theorem cutE_omega_of_side {s a0 X X' : T} (hs : z < s) (hsa : s ≤ a0)
    (hot : isOT X = true) (hot' : isOT X' = true)
    (hc : CutE s a0 X X') (hside : OmegaSide X X') : CutE s a0 (omega X) (omega X') := by
  have hbig := cutA_big hs hsa hc.toA
  cases hc with
  | here =>
    rw [omega_Om hbig.1, omega_Om hbig.2]
    exact .here
  | sub h =>
    rw [omega_Om hbig.1, omega_Om hbig.2]
    exact .sub h
  | @arg a x t hsw h =>
    have htn : t ≠ z := cutA_target_ne_zero h.toA
    rcases hside a x z t rfl rfl htn with ⟨hlo, hlo'⟩ | ⟨hlo, hlo', hhi⟩
    · have he := split_app (psi (succ a) z z) x
      have he' := split_app (psi (succ a) z z) t
      rw [hlo, app_z_right] at he
      rw [hlo', app_z_right] at he'
      rw [Ytosk.omega_big hot hbig.1, Ytosk.omega_big hot' hbig.2, if_pos hlo, if_pos hlo', he, he', app_z_right, app_z_right]
      exact .arg hsw h
    · rw [Ytosk.omega_big hot hbig.1, Ytosk.omega_big hot' hbig.2, if_neg hlo, if_neg hlo', ← hhi]
      apply CutE.arg hsw
      exact cutE_prefix (CutE.arg hsw h) _ (split_prefix_heads (le_of_le_bool hsw))
  | @rest a x c t hsw h =>
    rw [Ytosk.omega_big hot hbig.1, Ytosk.omega_big hot' hbig.2]
    apply CutE.arg hsw
    by_cases hlo : (split x (psi (succ a) z z)).2 = z
    · rw [if_pos hlo, if_pos hlo]
      exact cutE_prefix h _ (split_prefix_heads (le_of_le_bool hsw))
    · rw [if_neg hlo, if_neg hlo]
      exact cutE_prefix (CutE.rest hsw h) _ (split_prefix_heads (le_of_le_bool hsw))

theorem chain_base_end {M N : Mat} {ρ σ : Valn}
    (hR0M : R0P M) (hZ2M : Z2 M) (hCM : Cons M ρ) (hGM : Good3 M ρ)
    (hR0N : R0P N) (hZ2N : Z2 N) (hCN : Cons N σ) (hGN : Good3 N σ)
    {c : Nat} (hcM : c < M.length) (hcN : c < N.length)
    (huM : upg M c = some (c + 1)) (huN : upg N c = some (c + 1)) {s : T}
    (hvs : σ.v (c + 1) = s) : CutE s (ρ.v (c + 1)) (ρ.o c) (σ.o c) := by
  rw [chain_o_upg_next hR0M hZ2M hCM hGM hcM huM,
    chain_o_upg_next hR0N hZ2N hCN hGN hcN huN, hvs]
  exact .here

/-- At the outer summand spine, RightEnd needs here/arg/rest, not sub. -/
inductive CutERight (s a0 : T) : T → T → Prop
  | here : CutERight s a0 (psi a0 z z) (psi s z z)
  | arg {a x t : T} : le s a = true → CutE s a0 x t → CutERight s a0 (psi a x z) (psi a t z)
  | rest {a x c t : T} : le s a = true → CutERight s a0 c t → CutERight s a0 (psi a x c) (psi a x t)

theorem CutERight.toE {s a0 y y' : T} (h : CutERight s a0 y y') : CutE s a0 y y' := by
  induction h with
  | here => exact .here
  | arg hs h => exact .arg hs h
  | rest hs _ ih => exact .rest hs ih

theorem rightEnd_of_cutERight {s a0 sb y y' : T} (hsa : s < a0) (ha : a0 ≤ sb)
    (hot : isOT y = true) (hot' : isOT y' = true) (hc : CutERight s a0 y y') : RightEnd s sb y y' := by
  induction hc with
  | here =>
    refine ⟨z, psi a0 z z, psi s z z, rfl, rfl, ⟨hot, _, _, rfl⟩, ⟨hot', _, _, rfl⟩, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · exact psi_lt_psi.mpr (Or.inl hsa)
    · exact lt_theta_iff.mpr ha
  | @arg a x t hs h =>
    refine ⟨z, psi a x z, psi a t z, rfl, rfl, ⟨hot, _, _, rfl⟩, ⟨hot', _, _, rfl⟩, ?_, Or.inl ⟨a, x, t, rfl, rfl⟩⟩
    exact (CutE.arg hs h).strict hsa
  | @rest a x c t hs h ih =>
    obtain ⟨P, u, u', hc, ht, hu, hu', hlt, hshape⟩ := ih (isOT_rest hot) (isOT_rest hot')
    refine ⟨psi a x P, u, u', ?_, ?_, hu, hu', hlt, hshape⟩
    · simp only [app_psi, ← hc]
    · simp only [app_psi, ← ht]

theorem cutE_arg_of_nonzero {s a0 sb y sb' y' : T}
    (hc : CutE s a0 (psi sb y z) (psi sb' y' z)) (hy : y ≠ z) :
    sb = sb' ∧ CutE s a0 y y' := by
  cases hc with
  | here => exact False.elim (hy rfl)
  | sub h => exact False.elim (hy rfl)
  | arg _ h => exact ⟨rfl, h⟩
  | rest _ h => cases h

theorem cutE_step_of_side {s a0 va acc sb y sb' y' : T} (hsa : s ≤ a0)
    (hot : isOT (psi sb y z) = true) (hot' : isOT (psi sb' y' z) = true)
    (hc : CutE s a0 (psi sb y z) (psi sb' y' z))
    (hacc : ∀ q ∈ summands acc, psi sb y z ≤ q)
    (hside : StepSide s a0 va acc sb y sb' y') :
    CutE s a0 (step va acc sb y z) (step va acc sb' y' z) := by
  by_cases ht : Trigger va acc sb y
  · have ht' := hside.1.mp ht
    have hy : y ≠ z := by intro he; rw [he] at ht; exact T.not_lt_z acc ht.1
    obtain ⟨_, harg⟩ := cutE_arg_of_nonzero hc hy
    rw [step, if_pos ht, step, if_pos ht']
    rcases hside.2 ht with ⟨hl, hl', _⟩ | ⟨hl, hl', hh⟩
    · exact cutE_H_high hot hot' harg hl hl'
    · exact cutE_H_low hot hot' hc hl hl' hh
        (split_prefix_heads (cutsHG_lev (cutA_mem_of_le hsa hc.toA)))
  · have ht' : ¬ Trigger va acc sb' y' := fun h => ht (hside.1.mpr h)
    exact cutE_step_nontrigger hsa hc hacc ht ht'

/-- A single last summand has no nonempty summand prefix. -/
theorem prefix_of_single_eq {P t a b : T} (ht : Single t) (he : psi a b z = app P t) : P = z := by
  cases P with
  | z => rfl
  | psi p q r =>
    have htz : t ≠ z := by obtain ⟨_, v, x, rfl⟩ := ht; simp
    have hr : z = app r t := by
      have hh := congrArg (fun x => match x with | z => z | psi _ _ c => c) he
      exact hh
    exact False.elim (app_ne_z_right htz hr.symm)

/-- End cuts can change the outer subscript of the last argument summand. -/
theorem cutE_sub_obstacle :
    let s := one
    let a0 := succ one
    let sb := a0
    let y := psi (psi a0 z z) z z
    let y' := psi (psi s z z) z z
    s < a0 ∧ a0 ≤ sb ∧ isOT y = true ∧ isOT y' = true ∧
      isOT (psi sb y z) = true ∧ isOT (psi sb y' z) = true ∧
      CutE s a0 y y' ∧ AccLeP z y y' ∧ ¬ RightEnd s sb y y' := by
  dsimp only
  refine ⟨by decide, le_refl _, by decide, by decide, by decide, by decide, CutE.sub CutE.here, ?_, ?_⟩
  · intro P t t' _ _ _ _ _
    exact z_le P
  · intro hR
    obtain ⟨P, t, t', hy, hy', ht, _, _, hshape⟩ := hR
    have hp : P = z := prefix_of_single_eq ht hy
    subst P
    simp only [app_z] at hy hy'
    subst t; subst t'
    rcases hshape with ⟨w, x, x', he, he'⟩ | ⟨he, _⟩
    · have hw : psi (succ one) z z = w := by cases he; rfl
      have hw' : psi one z z = w := by cases he'; rfl
      have hf : psi (succ one) z z ≠ psi one z z := by decide
      exact hf (hw.trans hw'.symm)
    · exact (by decide : psi (psi one z z) z z ≠ psi one z z) he

/-- An inner end cut, used for the final root step. -/
inductive CutEN (s a0 : T) : T → T → Prop
  | sub {a t : T} : CutE s a0 a t → CutEN s a0 (psi a z z) (psi t z z)
  | arg {a x t : T} : CutE s a0 x t → CutEN s a0 (psi a x z) (psi a t z)
  | rest {a x c t : T} : CutEN s a0 c t → CutEN s a0 (psi a x c) (psi a x t)

theorem CutEN.toAN {s a0 y y' : T} (h : CutEN s a0 y y') : CutAN s a0 y y' := by
  induction h with
  | sub h => exact .sub h.toA
  | arg h => exact .arg h.toA
  | rest _ ih => exact .rest ih

theorem counted_link_end {M N : Mat} {ρ σ : Valn} {s a0 : T}
    (hCM : Cons M ρ) (hGM : Good3 M ρ) (hCN : Cons N σ) (hGN : Good3 N σ) (hsa : s ≤ a0)
    {a b : Nat} (e : CountLink M N a b) (hside : CountSide M N ρ σ s a0 a b e)
    (hc : CutE s a0 (ρ.o b) (σ.o b)) :
    CutE s a0 (ρ.o a) (σ.o a) ∧ CutEN s a0 (ρ.o a) (σ.o a) := by
  have hbCLM : b ∈ CL M a := by rw [e.clM]; simp
  have hbCLN : b ∈ CL N a := by rw [e.clN]; simp
  have hbM := (mem_children (cl_mem_children hbCLM)).2
  have hbN := (mem_children (cl_mem_children hbCLN)).2
  have haM : a < M.length := by have := (mem_children (cl_mem_children hbCLM)).1; omega
  have haN : a < N.length := by have := (mem_children (cl_mem_children hbCLN)).1; omega
  have hoM : ρ.o b = psi (ρ.v b) (argT M ρ b) z := o_cl_eq hCM hGM hbM
  have hoN : σ.o b = psi (σ.v b) (argT N σ b) z := o_cl_eq hCN hGN hbN
  have hc' : CutE s a0 (psi (ρ.v b) (argT M ρ b) z) (psi (σ.v b) (argT N σ b) z) := by
    rwa [hoM, hoN] at hc
  have hacc := acc_ge_last hCM hGM haM e.clM
  rw [hoM] at hacc
  have hotM : isOT (psi (ρ.v b) (argT M ρ b) z) = true := by rw [← hoM]; exact hGM.ot_o b hbM
  have hotN : isOT (psi (σ.v b) (argT N σ b) z) = true := by rw [← hoN]; exact hGN.ot_o b hbN
  have hy : CutE s a0 (argT M ρ a) (argT N σ a) := by
    rw [ACpF.c1_arg_last_step hCM hGM e.clM, ACpF.c1_arg_last_step hCN hGN e.clN,
      ← hside.vSame, ← hside.earlier]
    exact cutE_step_of_side hsa hotM hotN hc' hacc hside.step
  unfold argT at hy
  rw [← hside.vSame] at hy
  rw [o_cl_eq hCM hGM haM, o_cl_eq hCN hGN haN, ← hside.vSame]
  exact ⟨CutE.arg ((le_bool_iff _ _).mpr hside.level) hy, CutEN.arg hy⟩

private theorem end_sum_children_ot {M : Mat} {ρ : Valn} (hG : Good3 M ρ) (j : Nat) :
    isOT (sumN ((children M j).map ρ.o)) = true := by
  apply isOT_sumN
  intro t ht
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
  exact hG.ot_o d (mem_children hd).2

private theorem end_sum_bumps_ot {M : Mat} {ρ : Valn} (hG : Good3 M ρ) (a : Nat) :
    isOT (sumN (one :: (children M a).map (bumpTerm M ρ a))) = true := by
  apply isOT_sumN
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact isOT_one
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
    exact isOT_bumpTerm hG a d

theorem bump_link_end {M N : Mat} {ρ σ : Valn} {s a0 : T}
    (hXM : SInvX M) (hXN : SInvX N) (hCM : Cons M ρ) (hGM : Good3 M ρ)
    (hCN : Cons N σ) (hGN : Good3 N σ) (hs : z < s) (hsa : s ≤ a0)
    {a c : Nat} (e : BumpLink M N a c) (hside : BumpSide M N ρ σ s a c e)
    (hc : CutE s a0 (ρ.o c) (σ.o c)) :
    CutE s a0 (ρ.o a) (σ.o a) ∧ CutEN s a0 (ρ.o a) (σ.o a) := by
  have hcM := (mem_children e.kidM).2
  have hcN := (mem_children e.kidN).2
  have haM : a < M.length := by have := mem_children e.childM; omega
  have haN : a < N.length := by have := mem_children e.childN; omega
  have hGoM := end_sum_children_ot hGM e.j
  have hGoN := end_sum_children_ot hGN e.j
  have hGc := cutE_sum_of_tail (hGM.ot_o c hcM) (hGN.ot_o c hcN) hc hside.grandSum
  have hBWc := cutE_omega_of_side hs hsa hGoM hGoN hGc hside.grandOmega
  have hYoM := end_sum_bumps_ot hGM a
  have hYoN := end_sum_bumps_ot hGN a
  have hYc := cutE_sum_of_tail (isOT_omega hGoM) (isOT_omega hGoN) hBWc hside.bumpSum
  have hBWac := cutE_omega_of_side hs hsa hYoM hYoN hYc hside.bumpOmega
  have ha2M := hXM.toSInv.bumpE2 a e.j e.childM e.bumpM
  have ha2N := hXN.toSInv.bumpE2 a e.j e.childN e.bumpN
  have ha1M : entry M 1 a ≠ 0 := by intro he; have := hXM.toSInv.r12 a he; omega
  have ha1N : entry N 1 a ≠ 0 := by intro he; have := hXN.toSInv.r12 a he; omega
  have hvM : ρ.v a = add (vOpt ρ (par M 1 a))
      (omega (sumN (one :: (children M a).map (bumpTerm M ρ a)))) := by
    rw [(hCM a haM).2]
    unfold vRhs
    rw [if_neg ha1M, if_neg (by omega)]
    exact sf_ot (isOT_add (vOpt_ot hGM haM) (isOT_omega hYoM))
  have hvN : σ.v a = add (vOpt σ (par N 1 a))
      (omega (sumN (one :: (children N a).map (bumpTerm N σ a)))) := by
    rw [(hCN a haN).2]
    unfold vRhs
    rw [if_neg ha1N, if_neg (by omega)]
    exact sf_ot (isOT_add (vOpt_ot hGN haN) (isOT_omega hYoN))
  obtain ⟨P, hP, hP', hheads⟩ := hside.parentAdd
  have hvc : CutE s a0 (ρ.v a) (σ.v a) := by
    rw [hvM, hvN, ← hside.baseSame]
    exact cutE_add_retained hBWac hP hP' hheads
  obtain ⟨pre, hpre⟩ := ACpF.c1_last_list (children_sorted N a) e.childN e.lastN
  have htop : topped N a = true := by
    have hget : (children N a).getLast? = some e.j := by rw [hpre, List.getLast?_append]; simp
    unfold topped
    rw [hget]
    simpa using e.bumpN
  have hCL := ACpF.cl_nil_of_topped hXN.r0p hXN.z2 hXN.loc.1 hXN.loc.2.1 hXN.loc.2.2.1
    (k := N.length) (c0 := a) le_rfl haN (by simpa only [List.take_length] using htop)
  simp only [List.take_length] at hCL
  have hCLM : CL M a = [] := bump_start_cl_nil e hXM.r0p hXM.z2 hXM.loc.1 hXM.loc.2.1 hXM.loc.2.2.1
  rw [o_cl_eq hCM hGM haM, o_cl_eq hCN hGN haN, hCLM, hCL]
  exact ⟨CutE.sub hvc, CutEN.sub hvc⟩


theorem cutE_same_index_arg {s a0 sb y y' : T} (hsa : s < a0)
    (hc : CutE s a0 (psi sb y z) (psi sb y' z)) : CutE s a0 y y' := by
  cases hc with
  | here => exact False.elim (lt_irrefl _ hsa)
  | sub h => exact False.elim (lt_irrefl _ (h.strict hsa))
  | arg _ h => exact h
  | rest _ h => cases h

theorem ChainPathS6.restore_end_cut {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hSib3 : HSibColV3)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    (hXN : SInvX (G2 M r L n)) {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    {a : Nat} (hp : ChainPathS6 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) a)
    (ha : Anc0 M c0 a) (hnb : ∀ p, par M 0 a = some p → col M a ≠ Ytosk.bump M p)
    (hrka : rk true a < rk true r)
    (hbase : CutE (qnS M ρ r L q) (ρ.v q) (ρ.o (q - 1)) (σ.o (q - 1))) :
    ChainPathS5 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) a ∧
    CutE (qnS M ρ r L q) (ρ.v q) (ρ.o a) (σ.o a) ∧
    (a ≠ q - 1 → CutEN (qnS M ρ r L q) (ρ.v q) (ρ.o a) (σ.o a)) := by
  have I := coreW C.S C.I
  obtain ⟨hXM, hJ⟩ := sInvXJ_std C.std C.ne
  have hW : SibColW M ρ := sibColW_of_U hXM I.cons I.good
    (sibColU_of_3 C.std C.ne I.cons I.rank I.good (hSib3 M ρ rk C.std C.ne I.cons I.rank I.good))
  have hsa : qnS M ρ r L q < ρ.v q := qn_vqlt C.std C.ne I hlen hr hq hqr
  have hs0 : qnS M ρ r L q ≤ ρ.v c0 := le_trans hsa.le (c0_v_ge_q C.std C.ne I hlen hr hq hqr hncl hW hCL)
  have hs : z < qnS M ρ r L q := lt_of_le_of_lt (z_le (ρ.v r)) (qnS_gt M ρ r L q)
  induction hp with
  | base => exact ⟨.base, hbase, fun hn => False.elim (hn rfl)⟩
  | @counted a b e hside htail ih =>
    have hbCL : b ∈ CL M a := by rw [e.clM]; simp
    have hb := cl_mem_children hbCL
    have hbM := (mem_children hb).2
    have hbCLN : b ∈ CL (G2 M r L n) a := by rw [e.clN]; simp
    have hbN := (mem_children (cl_mem_children hbCLN)).2
    have haM : a < M.length := by have := (mem_children hb).1; omega
    have hab := anc0_of_child hb
    have hcb := ha.trans hab
    have hbcnt : Counted M a b := by simpa using (List.mem_filter.mp hbCL).2
    have hbnb : ∀ p, par M 0 b = some p → col M b ≠ Ytosk.bump M p := by
      intro p hp
      have heq : p = a := Option.some.inj (hp.symm.trans (mem_children_iff.mp hb).2)
      subst p
      exact hbcnt.1
    have hrkb := (I.rank a haM).2.1 b hb hbcnt.1 hbcnt.2
    obtain ⟨htail5, hcutB, _⟩ := ih hcb hbnb (by omega)
    have hcore : b ≠ q - 1 → CL M b ≠ [] →
        StepCore (qnS M ρ r L q) (ρ.v q) (ρ.v a) (spArg (ρ.v a) z (sumN (e.preM.map ρ.o)))
          (ρ.v b) (argT M ρ b) (argT (G2 M r L n) σ b) := by
      intro hbk hnil
      have hv := v_same_on_right_path C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hcb htail hnil
      have harg : CutE (qnS M ρ r L q) (ρ.v q) (argT M ρ b) (argT (G2 M r L n) σ b) := by
        have hc := hcutB
        have hoM : ρ.o b = psi (ρ.v b) (argT M ρ b) z := o_cl_eq I.cons I.good hbM
        have hoN : σ.o b = psi (ρ.v b) (argT (G2 M r L n) σ b) z := by
          rw [hv]
          exact o_cl_eq hCN hGN hbN
        rw [hoM, hoN] at hc
        exact cutE_same_index_arg hsa hc
      have hsb := path_v_ge_c0 C.std C.ne I hlen hr hq hqr hncl hCL hcb htail.anc hbk hbnb
      obtain ⟨hR, hA⟩ := hside.right hbk hnil
      exact stepCore_of_right (le_trans hs0 hsb) hR hA harg.toA
    obtain ⟨hclB, hnz⟩ := path_arguments_same_zero C hz h2 hlen hr hq hqr hn hCN hGN hCL hcb htail.anc
    have hstep : StepSide (qnS M ρ r L q) (ρ.v q) (ρ.v a)
        (spArg (ρ.v a) z (sumN (e.preM.map ρ.o))) (ρ.v b) (argT M ρ b)
        (σ.v b) (argT (G2 M r L n) σ b) := by
      by_cases hbk : b = q - 1
      · have hup := ACpF.c1_upg_pred C.std C.ne I hlen hr hq hqr hncl
        have hrq := par_lt M 0 _ _ (par0_q_t2 C.std C.ne I hlen hr hq hqr)
        have hu : upg M b = some (b + 1) := by rw [hbk, Nat.sub_add_cancel (show 1 ≤ q by omega)]; exact hup
        exact stepSide_endpoint I.r0p hu hclB _ _ _ _
      · by_cases hnil : CL M b = []
        · have hy : argT M ρ b = z := by simp [argT, hnil, sumN, spArg]
          have hy' : argT (G2 M r L n) σ b = z := by simp [argT, hclB, hnil, sumN, spArg]
          rw [hy, hy']
          exact stepSide_zero _ _ _ _ _ _
        · have hv := v_same_on_right_path C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hcb htail hnil
          exact stepSide_of_core hv hnz (hcore hbk hnil)
    have hane : a ≠ q - 1 := by have := htail.anc.le; have := (mem_children hb).1; omega
    have hlevel := path_v_ge_c0 C.std C.ne I hlen hr hq hqr hncl hCL ha (hab.trans htail.anc) hane hnb
    have hfull : CountSide M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) a b e :=
      ⟨count_v_same C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL ha htail.anc e,
       le_trans hs0 hlevel, count_earlier C hz h2 hlen hr hq hqr hn hCN hGN hCL ha htail.anc e hrka, hstep⟩
    have hc := counted_link_end I.cons I.good hCN hGN hsa.le e hfull hcutB
    exact ⟨.counted e ⟨hcore⟩ htail5, hc.1, fun _ => hc.2⟩
  | @bump a c e hside htail ih =>
    have hac := (anc0_of_child e.childM).trans (anc0_of_child e.kidM)
    have haM : a < M.length := by have := (mem_children e.childM).1; have := (mem_children e.childM).2; omega
    have hc2 : entry M 2 c = 0 := by
      by_contra hn
      have hc1 := hJ c e.j hn (mem_children_iff.mp e.kidM).2
      have hj1 := e1_of_col e.bumpM
      exact hn (hXM.loc.2.2.2 a e.j c e.childM e.bumpM e.kidM (by omega)).1
    have hcnb : ∀ p, par M 0 c = some p → col M c ≠ Ytosk.bump M p := by
      intro p _ hb
      have := e2_of_col hb
      omega
    have ha2 : entry M 2 a ≠ 0 := by have := I.be a e.j e.childM e.bumpM; omega
    have ha1 : entry M 1 a ≠ 0 := by intro h0; exact ha2 (I.r12 a h0)
    have hrkc := ((I.rank a haM).2.2 ha1).2.2 ha2 e.j e.childM e.bumpM c e.kidM
    have hrkva := (I.rank a haM).1
    obtain ⟨htail5, hcutC, _⟩ := ih (ha.trans hac) hcnb (by omega)
    have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
    have hra : r < a := by have := (mem_children (cl_mem_children hcCL)).1; have := ha.le; omega
    have hrest := bumpSide_of_retained C hz h2 hlen hr hq hqr hn hCN hGN e hra htail.anc hrka hside
    have hfull : BumpSide M (G2 M r L n) ρ σ (qnS M ρ r L q) a c e :=
      ⟨chain_base_same C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL ha (hac.trans htail.anc),
       hrest.grandSum, hrest.grandOmega, hrest.bumpSum, hrest.bumpOmega, hrest.parentAdd⟩
    have hc := bump_link_end hXM hXN I.cons I.good hCN hGN hs hsa.le e hfull hcutC
    exact ⟨.bump e hside htail5, hc.1, fun _ => hc.2⟩


theorem restore_end_C2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hSib3 : HSibColV3)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    (hp : ChainPathS6 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0) :
    ChainPathS5 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∧
    CutE (qnS M ρ r L q) (ρ.v q) (ρ.o c0) (σ.o c0) ∧
    (c0 ≠ q - 1 → CutEN (qnS M ρ r L q) (ρ.v q) (ρ.o c0) (σ.o c0)) := by
  have I := coreW C.S C.I
  obtain ⟨hXM, hJM⟩ := sInvXJ_std C.std C.ne
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  obtain ⟨hpq, _, _⟩ := c_q_facts C.std C.ne I hlen hr hq hqr hncl
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hL2 : 2 ≤ L := by omega
  have hx : M.length - 1 = r + L := by omega
  have hxM : r + L < M.length := by omega
  have h2x : 0 < entry M 2 (r + L) := by
    obtain ⟨_, _, _, he, _, _⟩ := (par2_iff M hxM).mp hr
    have he' : entry M 2 r < entry M 2 (r + L) := he
    omega
  have hz : col M (M.length - 1) ≠ (0, 0, 0) := by
    intro he
    have h := e2_of_col he
    rw [hx] at h
    omega
  have h2 : TRIO.srow M (M.length - 1) = 2 := by
    unfold TRIO.srow
    rw [hx]
    simp only [show 0 < TRIO.entry M 2 (r + L) from h2x, if_true]
  have hexp : expand M n = G2 M r L n := by
    have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
    have he := expand_eq_gexp M n (by omega) hzT (by rw [h2, hx]; exact hr)
    rw [h2, hx] at he
    simpa only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] using he
  have hNstd : Std (G2 M r L n) := by rw [← hexp]; exact Std.exp n C.std
  have hlenN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hprod := Nat.mul_le_mul_right L hn
  have hMN : M.length ≤ (G2 M r L n).length := by rw [hlenN]; omega
  have hNne : G2 M r L n ≠ SRO := by
    rw [← hexp]
    exact expand_ne_SRO C.std n
  have hXN := (sInvXJ_std hNstd hNne).1
  have hqm : q - 1 + 1 = q := by omega
  have hbaseM : upg M (q - 1) = some (q - 1 + 1) := by
    rw [hqm]
    exact ACpF.c1_upg_pred C.std C.ne I hlen hr hq hqr hncl
  have hbaseN : upg (G2 M r L n) (q - 1) = some (q - 1 + 1) := by
    rw [← upg_take (G2 M r L n) (show q - 1 + 1 < r + L by omega),
      gexp_take_x hlen (show 1 ≤ n by omega), upg_take M (show q - 1 + 1 < r + L by omega)]
    exact hbaseM
  have hvq := vq_eq_gexp C.std C.ne I hz h2 hlen hr hn hCN hq hqr
  have hbase : CutE (qnS M ρ r L q) (ρ.v q) (ρ.o (q - 1)) (σ.o (q - 1)) := by
    have h := chain_base_end I.r0p I.z2 I.cons I.good hXN.r0p hXN.z2 hCN hGN
      (c := q - 1) (by omega) (by omega) hbaseM hbaseN (s := qnS M ρ r L q) (by rwa [hqm])
    simpa only [hqm] using h
  have hs : z < qnS M ρ r L q := lt_of_le_of_lt (z_le (ρ.v r)) (qnS_gt M ρ r L q)
  have hsa : qnS M ρ r L q ≤ ρ.v q := le_of_lt (qn_vqlt C.std C.ne I hlen hr hq hqr)
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hc := cl_mem_children hcCL
  have hcCnt : Counted M r c0 := by simpa using (List.mem_filter.mp hcCL).2
  have hrM : r < M.length := by have := (mem_children hc).1; have := (mem_children hc).2; omega
  have hrkc := (I.rank r hrM).2.1 c0 hc hcCnt.1 hcCnt.2
  have hcnb : ∀ p, par M 0 c0 = some p → col M c0 ≠ Ytosk.bump M p := by
    intro p hp
    have heq : p = r := Option.some.inj (hp.symm.trans (mem_children_iff.mp hc).2)
    subst p
    exact hcCnt.1
  exact hp.restore_end_cut C hSib3 hz h2 hlen hr hq hqr hncl hn hCN hGN hXN hCL (Anc0.refl _) hcnb hrkc hbase

/- CutE.sub alone cannot give RightEnd; the continuation below excludes its
entry into argument summands by the counted-target shape condition. -/

end Ytosk.AC2

#print axioms Ytosk.AC2.CutE.toA
#print axioms Ytosk.AC2.CutE.strict
#print axioms Ytosk.AC2.cutE_prefix
#print axioms Ytosk.AC2.cutE_add_retained
#print axioms Ytosk.AC2.cutE_sum_of_tail
#print axioms Ytosk.AC2.cutE_add_last
#print axioms Ytosk.AC2.cutE_step_nontrigger
#print axioms Ytosk.AC2.cutE_H_low
#print axioms Ytosk.AC2.cutE_H_high
#print axioms Ytosk.AC2.cutE_omega_of_side
#print axioms Ytosk.AC2.chain_base_end
#print axioms Ytosk.AC2.CutERight.toE
#print axioms Ytosk.AC2.rightEnd_of_cutERight
#print axioms Ytosk.AC2.cutE_arg_of_nonzero
#print axioms Ytosk.AC2.cutE_step_of_side
#print axioms Ytosk.AC2.prefix_of_single_eq
#print axioms Ytosk.AC2.cutE_sub_obstacle
#print axioms Ytosk.AC2.CutEN.toAN
#print axioms Ytosk.AC2.counted_link_end
#print axioms Ytosk.AC2.bump_link_end
#print axioms Ytosk.AC2.cutE_same_index_arg
#print axioms Ytosk.AC2.ChainPathS6.restore_end_cut
#print axioms Ytosk.AC2.restore_end_C2

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF

theorem cutERight_prefix {s a0 y y' : T} (hc : CutERight s a0 y y') :
    ∀ P, (∀ q ∈ summands P, s ≤ lev q) → CutERight s a0 (app P y) (app P y')
  | z, _ => hc
  | psi a x c, hP => by
    have hsa : s ≤ a := hP (psi a x z) (by simp [summands])
    apply CutERight.rest ((le_bool_iff _ _).mpr hsa)
    exact cutERight_prefix hc c (fun q hq => hP q (by simp [summands, hq]))

/-- A counted step preserves the outer summand-spine restriction. -/
theorem cutERight_step_of_side {s a0 va acc sb y sb' y' : T} (hsa : s ≤ a0)
    (hot : isOT (psi sb y z) = true) (hot' : isOT (psi sb' y' z) = true)
    (hc : CutERight s a0 (psi sb y z) (psi sb' y' z))
    (harg : Trigger va acc sb y → CutERight s a0 y y')
    (hacc : ∀ q ∈ summands acc, psi sb y z ≤ q)
    (hside : StepSide s a0 va acc sb y sb' y') :
    CutERight s a0 (step va acc sb y z) (step va acc sb' y' z) := by
  by_cases ht : Trigger va acc sb y
  · have ht' := hside.1.mp ht
    rw [step, if_pos ht, step, if_pos ht']
    rcases hside.2 ht with ⟨hl, hl', _⟩ | ⟨hl, hl', hh⟩
    · have he := split_app (psi (succ sb) z z) y
      have he' := split_app (psi (succ sb') z z) y'
      rw [hl, app_z_right] at he
      rw [hl', app_z_right] at he'
      rw [H_eq hot, H_eq hot', if_pos hl, if_pos hl', app_z_right, app_z_right, he, he']
      exact harg ht
    · rw [H_eq hot, H_eq hot', if_neg hl, if_neg hl', ← hh]
      exact cutERight_prefix hc _
        (split_prefix_heads (cutsHG_lev (cutA_mem_of_le hsa hc.toE.toA)))
  · have ht' : ¬ Trigger va acc sb' y' := fun h => ht (hside.1.mpr h)
    rw [step, if_neg ht, step, if_neg ht',
      add_eq_app_of_ge ⟨sb, y, rfl⟩ acc hacc,
      add_eq_app_of_ge ⟨sb', y', rfl⟩ acc (fun q hq => le_trans (cutA_le hsa hc.toE.toA) (hacc q hq))]
    exact cutERight_prefix hc acc (cutA_acc_heads hsa hc.toE.toA hacc)

structure CountSideR7 (M N : Mat) (ρ σ : Valn) (s a0 : T) (k a b : Nat) (e : CountLink M N a b) : Prop where
  tgt : b ≠ k → CL M b ≠ []
  acc : b ≠ k → CL M b ≠ [] →
    AccLeP (spArg (ρ.v a) z (sumN (e.preM.map ρ.o))) (argT M ρ b) (argT N σ b)

inductive ChainPathS7 (M N : Mat) (ρ σ : Valn) (s a0 : T) (k : Nat) : Nat → Prop
  | base : ChainPathS7 M N ρ σ s a0 k k
  | counted {a b} (e : CountLink M N a b) : CountSideR7 M N ρ σ s a0 k a b e →
      ChainPathS7 M N ρ σ s a0 k b → ChainPathS7 M N ρ σ s a0 k a
  | bump {a c} (e : BumpLink M N a c) : BumpSideR2 M N ρ σ s a c e →
      ChainPathS7 M N ρ σ s a0 k c → ChainPathS7 M N ρ σ s a0 k a

theorem ChainPathS7.toPath {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathS7 M N ρ σ s a0 k a) : ChainPath M N k a := by
  induction hp with
  | base => exact .base
  | counted e _ _ ih => exact .counted e ih
  | bump e _ _ ih => exact .bump e ih

theorem ChainPathS7.anc {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathS7 M N ρ σ s a0 k a) : Anc0 M a k := hp.toPath.anc

def C2ChainPathR7 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      ChainPathS7 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∧
      (CL M c0 ≠ [] → AccLeP (spArg (ρ.v r) z (sumN (pre.map ρ.o)))
        (argT M ρ c0) (argT (G2 M r L n) σ c0))

theorem chain_base_right {M N : Mat} {ρ σ : Valn}
    (hR0M : R0P M) (hZ2M : Z2 M) (hCM : Cons M ρ) (hGM : Good3 M ρ)
    (hR0N : R0P N) (hZ2N : Z2 N) (hCN : Cons N σ) (hGN : Good3 N σ)
    {c : Nat} (hcM : c < M.length) (hcN : c < N.length)
    (huM : upg M c = some (c + 1)) (huN : upg N c = some (c + 1)) {s : T}
    (hvs : σ.v (c + 1) = s) : CutERight s (ρ.v (c + 1)) (ρ.o c) (σ.o c) := by
  rw [chain_o_upg_next hR0M hZ2M hCM hGM hcM huM,
    chain_o_upg_next hR0N hZ2N hCN hGN hcN huN, hvs]
  exact .here


theorem v_same_on_shape_path {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 a : Nat} (hCL : CL M r = pre ++ [c0]) (hca : Anc0 M c0 a)
    (hp : ChainPathS7 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) a)
    (hnil : CL M a ≠ []) : ρ.v a = σ.v a := by
  have I := coreW C.S C.I
  cases hp with
  | base =>
    have hu := ACpF.c1_upg_pred C.std C.ne I hlen hr hq hqr hncl
    have hqx := par_lt M 0 _ _ hq
    have hpq := par0_q_t2 C.std C.ne I hlen hr hq hqr
    have hrq := par_lt M 0 _ _ hpq
    have hy : argT M ρ (q - 1) = z := argT_upg_next I.r0p (by simpa [Nat.sub_add_cancel (show 1 ≤ q by omega)] using hu)
    have hnz := (argT_ne_zero_iff I.cons I.good (a := q - 1) (by omega)).2 hnil
    exact False.elim (hnz hy)
  | counted e _ tail => exact count_v_same C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hca tail.anc e
  | bump e _ _ => exact False.elim (hnil (bump_start_cl_nil e I.r0p I.z2 I.sd I.z1 I.be))



/-- The target-shape condition keeps sub cuts out of argument summand spines. -/
theorem ChainPathS7.restore_right {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hSib3 : HSibColV3)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    (hXN : SInvX (G2 M r L n)) {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    {a : Nat} (hp : ChainPathS7 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) a)
    (ha : Anc0 M c0 a) (hnb : ∀ p, par M 0 a = some p → col M a ≠ Ytosk.bump M p)
    (hrka : rk true a < rk true r)
    (hbase : CutERight (qnS M ρ r L q) (ρ.v q) (ρ.o (q - 1)) (σ.o (q - 1))) :
    ChainPathS6 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) a ∧
    CutE (qnS M ρ r L q) (ρ.v q) (ρ.o a) (σ.o a) ∧
    (CL M a ≠ [] → CutERight (qnS M ρ r L q) (ρ.v q) (argT M ρ a) (argT (G2 M r L n) σ a)) := by
  have I := coreW C.S C.I
  obtain ⟨hXM, hJ⟩ := sInvXJ_std C.std C.ne
  have hW : SibColW M ρ := sibColW_of_U hXM I.cons I.good
    (sibColU_of_3 C.std C.ne I.cons I.rank I.good (hSib3 M ρ rk C.std C.ne I.cons I.rank I.good))
  have hsa : qnS M ρ r L q < ρ.v q := qn_vqlt C.std C.ne I hlen hr hq hqr
  have ha0 : ρ.v q ≤ ρ.v c0 := c0_v_ge_q C.std C.ne I hlen hr hq hqr hncl hW hCL
  have hs0 := le_trans hsa.le ha0
  have hs : z < qnS M ρ r L q := lt_of_le_of_lt (z_le (ρ.v r)) (qnS_gt M ρ r L q)
  induction hp with
  | base =>
    refine ⟨.base, hbase.toE, ?_⟩
    intro hnil
    have hup := ACpF.c1_upg_pred C.std C.ne I hlen hr hq hqr hncl
    have hrq := par_lt M 0 _ _ (par0_q_t2 C.std C.ne I hlen hr hq hqr)
    have hqx := par_lt M 0 _ _ hq
    have hy : argT M ρ (q - 1) = z := argT_upg_next I.r0p (by simpa [Nat.sub_add_cancel (show 1 ≤ q by omega)] using hup)
    exact False.elim (((argT_ne_zero_iff I.cons I.good (a := q - 1) (by omega)).2 hnil) hy)
  | @counted a b e hside htail ih =>
    have hbCL : b ∈ CL M a := by rw [e.clM]; simp
    have hb := cl_mem_children hbCL
    have hbM := (mem_children hb).2
    have hbN := (mem_children (cl_mem_children (show b ∈ CL (G2 M r L n) a by rw [e.clN]; simp))).2
    have haM : a < M.length := by have := (mem_children hb).1; omega
    have haN : a < (G2 M r L n).length := by
      have := (mem_children (cl_mem_children (show b ∈ CL (G2 M r L n) a by rw [e.clN]; simp))).1
      omega
    have hab := anc0_of_child hb
    have hcb := ha.trans hab
    have hbcnt : Counted M a b := by simpa using (List.mem_filter.mp hbCL).2
    have hbnb : ∀ p, par M 0 b = some p → col M b ≠ Ytosk.bump M p := by
      intro p hp
      have heq : p = a := Option.some.inj (hp.symm.trans (mem_children_iff.mp hb).2)
      subst p
      exact hbcnt.1
    have hrkb := (I.rank a haM).2.1 b hb hbcnt.1 hbcnt.2
    obtain ⟨htail6, hcutB, hargB⟩ := ih hcb hbnb (by omega)
    have hoM : ρ.o b = psi (ρ.v b) (argT M ρ b) z := o_cl_eq I.cons I.good hbM
    have hoN : σ.o b = psi (σ.v b) (argT (G2 M r L n) σ b) z := o_cl_eq hCN hGN hbN
    have hotM : isOT (psi (ρ.v b) (argT M ρ b) z) = true := by rw [← hoM]; exact I.good.ot_o b hbM
    have hotN : isOT (psi (σ.v b) (argT (G2 M r L n) σ b) z) = true := by rw [← hoN]; exact hGN.ot_o b hbN
    have hRight : b ≠ q - 1 → CL M b ≠ [] →
        RightEnd (qnS M ρ r L q) (ρ.v b) (argT M ρ b) (argT (G2 M r L n) σ b) ∧
        AccLeP (spArg (ρ.v a) z (sumN (e.preM.map ρ.o))) (argT M ρ b) (argT (G2 M r L n) σ b) := by
      intro hbk hnil
      have hvb := path_v_ge_c0 C.std C.ne I hlen hr hq hqr hncl hCL hcb htail.anc hbk hbnb
      exact ⟨rightEnd_of_cutERight hsa (le_trans ha0 hvb) (isOT_arg hotM) (isOT_arg hotN) (hargB hnil),
        hside.acc hbk hnil⟩
    have hcore : b ≠ q - 1 → CL M b ≠ [] →
        StepCore (qnS M ρ r L q) (ρ.v q) (ρ.v a) (spArg (ρ.v a) z (sumN (e.preM.map ρ.o)))
          (ρ.v b) (argT M ρ b) (argT (G2 M r L n) σ b) := by
      intro hbk hnil
      have hvb := path_v_ge_c0 C.std C.ne I hlen hr hq hqr hncl hCL hcb htail.anc hbk hbnb
      obtain ⟨hR, hA⟩ := hRight hbk hnil
      exact stepCore_of_right (le_trans hs0 hvb) hR hA (hargB hnil).toE.toA
    obtain ⟨hclB, hnz⟩ := path_arguments_same_zero C hz h2 hlen hr hq hqr hn hCN hGN hCL hcb htail.anc
    have hstep : StepSide (qnS M ρ r L q) (ρ.v q) (ρ.v a)
        (spArg (ρ.v a) z (sumN (e.preM.map ρ.o))) (ρ.v b) (argT M ρ b)
        (σ.v b) (argT (G2 M r L n) σ b) := by
      by_cases hbk : b = q - 1
      · have hup := ACpF.c1_upg_pred C.std C.ne I hlen hr hq hqr hncl
        have hrq := par_lt M 0 _ _ (par0_q_t2 C.std C.ne I hlen hr hq hqr)
        have hu : upg M b = some (b + 1) := by rw [hbk, Nat.sub_add_cancel (show 1 ≤ q by omega)]; exact hup
        exact stepSide_endpoint I.r0p hu hclB _ _ _ _
      · have hnil := hside.tgt hbk
        have hv := v_same_on_shape_path C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hcb htail hnil
        exact stepSide_of_core hv hnz (hcore hbk hnil)
    have hchildR : CutERight (qnS M ρ r L q) (ρ.v q) (ρ.o b) (σ.o b) := by
      by_cases hbk : b = q - 1
      · simpa [hbk] using hbase
      · have hnil := hside.tgt hbk
        have hv := v_same_on_shape_path C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hcb htail hnil
        have hvb := path_v_ge_c0 C.std C.ne I hlen hr hq hqr hncl hCL hcb htail.anc hbk hbnb
        have hoN' : σ.o b = psi (ρ.v b) (argT (G2 M r L n) σ b) z := by rw [hv]; exact hoN
        rw [hoM, hoN']
        exact CutERight.arg ((le_bool_iff _ _).mpr (le_trans hs0 hvb)) (hargB hnil).toE
    have hchildP : CutERight (qnS M ρ r L q) (ρ.v q)
        (psi (ρ.v b) (argT M ρ b) z) (psi (σ.v b) (argT (G2 M r L n) σ b) z) := by
      rwa [hoM, hoN] at hchildR
    have hargT : Trigger (ρ.v a) (spArg (ρ.v a) z (sumN (e.preM.map ρ.o))) (ρ.v b) (argT M ρ b) →
        CutERight (qnS M ρ r L q) (ρ.v q) (argT M ρ b) (argT (G2 M r L n) σ b) := by
      intro ht
      by_cases hbk : b = q - 1
      · have hup := ACpF.c1_upg_pred C.std C.ne I hlen hr hq hqr hncl
        have hrq := par_lt M 0 _ _ (par0_q_t2 C.std C.ne I hlen hr hq hqr)
        have hy : argT M ρ b = z := by
          apply argT_upg_next I.r0p
          rw [hbk, Nat.sub_add_cancel (show 1 ≤ q by omega)]
          exact hup
        rw [hy] at ht
        exact False.elim (T.not_lt_z _ ht.1)
      · exact hargB (hside.tgt hbk)
    have hva := count_v_same C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL ha htail.anc e
    have hearlier := count_earlier C hz h2 hlen hr hq hqr hn hCN hGN hCL ha htail.anc e hrka
    have hacc := acc_ge_last I.cons I.good haM e.clM
    rw [hoM] at hacc
    have hargA : CutERight (qnS M ρ r L q) (ρ.v q) (argT M ρ a) (argT (G2 M r L n) σ a) := by
      rw [ACpF.c1_arg_last_step I.cons I.good e.clM, ACpF.c1_arg_last_step hCN hGN e.clN, ← hva, ← hearlier]
      exact cutERight_step_of_side hsa.le hotM hotN hchildP hargT hacc hstep
    have hane : a ≠ q - 1 := by have := htail.anc.le; have := (mem_children hb).1; omega
    have hlevel := path_v_ge_c0 C.std C.ne I hlen hr hq hqr hncl hCL ha (hab.trans htail.anc) hane hnb
    have hcutA : CutE (qnS M ρ r L q) (ρ.v q) (ρ.o a) (σ.o a) := by
      have hoaM : ρ.o a = psi (ρ.v a) (argT M ρ a) z := o_cl_eq I.cons I.good haM
      have hoaN : σ.o a = psi (ρ.v a) (argT (G2 M r L n) σ a) z := by
        rw [hva]
        exact o_cl_eq hCN hGN haN
      rw [hoaM, hoaN]
      exact CutE.arg ((le_bool_iff _ _).mpr (le_trans hs0 hlevel)) hargA.toE
    exact ⟨.counted e ⟨hRight⟩ htail6, hcutA, fun _ => hargA⟩
  | @bump a c e hside htail ih =>
    have hac := (anc0_of_child e.childM).trans (anc0_of_child e.kidM)
    have haM : a < M.length := by have := (mem_children e.childM).1; have := (mem_children e.childM).2; omega
    have hc2 : entry M 2 c = 0 := by
      by_contra hn
      have hc1 := hJ c e.j hn (mem_children_iff.mp e.kidM).2
      have hj1 := e1_of_col e.bumpM
      exact hn (hXM.loc.2.2.2 a e.j c e.childM e.bumpM e.kidM (by omega)).1
    have hcnb : ∀ p, par M 0 c = some p → col M c ≠ Ytosk.bump M p := by
      intro p _ hb
      have := e2_of_col hb
      omega
    have ha2 : entry M 2 a ≠ 0 := by have := I.be a e.j e.childM e.bumpM; omega
    have ha1 : entry M 1 a ≠ 0 := by intro h0; exact ha2 (I.r12 a h0)
    have hrkc := ((I.rank a haM).2.2 ha1).2.2 ha2 e.j e.childM e.bumpM c e.kidM
    have hrkva := (I.rank a haM).1
    obtain ⟨htail6, hcutC, _⟩ := ih (ha.trans hac) hcnb (by omega)
    have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
    have hra : r < a := by have := (mem_children (cl_mem_children hcCL)).1; have := ha.le; omega
    have hrest := bumpSide_of_retained C hz h2 hlen hr hq hqr hn hCN hGN e hra htail.anc hrka hside
    have hfull : BumpSide M (G2 M r L n) ρ σ (qnS M ρ r L q) a c e :=
      ⟨chain_base_same C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL ha (hac.trans htail.anc),
       hrest.grandSum, hrest.grandOmega, hrest.bumpSum, hrest.bumpOmega, hrest.parentAdd⟩
    have hc := bump_link_end hXM hXN I.cons I.good hCN hGN hs hsa.le e hfull hcutC
    exact ⟨.bump e hside htail6, hc.1, fun hnil => False.elim (hnil (bump_start_cl_nil e I.r0p I.z2 I.sd I.z1 I.be))⟩

theorem restore_right_C2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hSib3 : HSibColV3)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    (hp : ChainPathS7 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0) :
    ChainPathS6 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∧
    CutE (qnS M ρ r L q) (ρ.v q) (ρ.o c0) (σ.o c0) ∧
    (CL M c0 ≠ [] → CutERight (qnS M ρ r L q) (ρ.v q) (argT M ρ c0) (argT (G2 M r L n) σ c0)) := by
  have I := coreW C.S C.I
  obtain ⟨hXM, hJM⟩ := sInvXJ_std C.std C.ne
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  obtain ⟨hpq, _, _⟩ := c_q_facts C.std C.ne I hlen hr hq hqr hncl
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hL2 : 2 ≤ L := by omega
  have hx : M.length - 1 = r + L := by omega
  have hxM : r + L < M.length := by omega
  have h2x : 0 < entry M 2 (r + L) := by
    obtain ⟨_, _, _, he, _, _⟩ := (par2_iff M hxM).mp hr
    have he' : entry M 2 r < entry M 2 (r + L) := he
    omega
  have hz : col M (M.length - 1) ≠ (0, 0, 0) := by
    intro he
    have h := e2_of_col he
    rw [hx] at h
    omega
  have h2 : TRIO.srow M (M.length - 1) = 2 := by
    unfold TRIO.srow
    rw [hx]
    simp only [show 0 < TRIO.entry M 2 (r + L) from h2x, if_true]
  have hexp : expand M n = G2 M r L n := by
    have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
    have he := expand_eq_gexp M n (by omega) hzT (by rw [h2, hx]; exact hr)
    rw [h2, hx] at he
    simpa only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] using he
  have hNstd : Std (G2 M r L n) := by rw [← hexp]; exact Std.exp n C.std
  have hlenN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hprod := Nat.mul_le_mul_right L hn
  have hMN : M.length ≤ (G2 M r L n).length := by rw [hlenN]; omega
  have hNne : G2 M r L n ≠ SRO := by
    rw [← hexp]
    exact expand_ne_SRO C.std n
  have hXN := (sInvXJ_std hNstd hNne).1
  have hqm : q - 1 + 1 = q := by omega
  have hbaseM : upg M (q - 1) = some (q - 1 + 1) := by
    rw [hqm]
    exact ACpF.c1_upg_pred C.std C.ne I hlen hr hq hqr hncl
  have hbaseN : upg (G2 M r L n) (q - 1) = some (q - 1 + 1) := by
    rw [← upg_take (G2 M r L n) (show q - 1 + 1 < r + L by omega),
      gexp_take_x hlen (show 1 ≤ n by omega), upg_take M (show q - 1 + 1 < r + L by omega)]
    exact hbaseM
  have hvq := vq_eq_gexp C.std C.ne I hz h2 hlen hr hn hCN hq hqr
  have hbase : CutERight (qnS M ρ r L q) (ρ.v q) (ρ.o (q - 1)) (σ.o (q - 1)) := by
    have h := chain_base_right I.r0p I.z2 I.cons I.good hXN.r0p hXN.z2 hCN hGN
      (c := q - 1) (by omega) (by omega) hbaseM hbaseN (s := qnS M ρ r L q) (by rwa [hqm])
    simpa only [hqm] using h
  have hs : z < qnS M ρ r L q := lt_of_le_of_lt (z_le (ρ.v r)) (qnS_gt M ρ r L q)
  have hsa : qnS M ρ r L q ≤ ρ.v q := le_of_lt (qn_vqlt C.std C.ne I hlen hr hq hqr)
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hc := cl_mem_children hcCL
  have hcCnt : Counted M r c0 := by simpa using (List.mem_filter.mp hcCL).2
  have hrM : r < M.length := by have := (mem_children hc).1; have := (mem_children hc).2; omega
  have hrkc := (I.rank r hrM).2.1 c0 hc hcCnt.1 hcCnt.2
  have hcnb : ∀ p, par M 0 c0 = some p → col M c0 ≠ Ytosk.bump M p := by
    intro p hp
    have heq : p = r := Option.some.inj (hp.symm.trans (mem_children_iff.mp hc).2)
    subst p
    exact hcCnt.1
  exact hp.restore_right C hSib3 hz h2 hlen hr hq hqr hncl hn hCN hGN hXN hCL (Anc0.refl _) hcnb hrkc hbase


theorem chainPathS6_of_S7 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hSib3 : HSibColV3)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    (hp : ChainPathS7 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0) :
    ChainPathS6 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 :=
  (restore_right_C2 C hSib3 hlen hr hq hqr hncl hn hCN hGN hCL hp).1

theorem hC2PathR6_of_R7 (hSib3 : HSibColV3)
    (h : T2AtV3 (fun M ρ => C2At C2ChainPathR7 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2ChainPathR6 M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN
  obtain ⟨pre, c0, hCL, hne, hp, hacc⟩ := h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN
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
    (hC2PathR7 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR7 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR7 hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res58
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res57 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR6_of_R7 hSib3 hC2PathR7) hInL hP hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res68
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res67 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR6_of_R7 hSib3 hC2PathR7) hInL hP hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF








#print axioms Ytosk.AC2.cutERight_prefix
#print axioms Ytosk.AC2.cutERight_step_of_side
#print axioms Ytosk.AC2.chain_base_right
#print axioms Ytosk.AC2.v_same_on_shape_path
#print axioms Ytosk.AC2.ChainPathS7.restore_right
#print axioms Ytosk.AC2.restore_right_C2
#print axioms Ytosk.AC2.chainPathS6_of_S7
#print axioms Ytosk.AC2.hC2PathR6_of_R7
#print axioms Ytosk.V3Main.SeedPF.translation_order_res58
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res68
