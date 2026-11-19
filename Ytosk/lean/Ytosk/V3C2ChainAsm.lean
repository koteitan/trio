import Ytosk.V3C2Chain
import Ytosk.V3InvK

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF

/-- Split stability is needed only when a cut enters a head argument. -/
def OmegaSide (X X' : T) : Prop :=
  ∀ w b c b', X = psi w b c → X' = psi w b' z → b' ≠ z →
    ((split b (psi (succ w) z z)).2 = z ∧ (split b' (psi (succ w) z z)).2 = z) ∨
    ((split b (psi (succ w) z z)).2 ≠ z ∧ (split b' (psi (succ w) z z)).2 ≠ z ∧
      (split b (psi (succ w) z z)).1 = (split b' (psi (succ w) z z)).1)

theorem cutA_target_ne_zero {s a0 X X' : T} (h : CutA s a0 X X') : X' ≠ z := by
  cases h <;> simp

theorem omega_of_side {s a0 X X' : T} (hs : z < s) (hsa : s ≤ a0)
    (hot : isOT X = true) (hot' : isOT X' = true)
    (hc : CutA s a0 X X') (hside : OmegaSide X X') : CutA s a0 (omega X) (omega X') := by
  have hbig := cutA_big hs hsa hc
  cases hc with
  | here => exact cutA_omega_here hs hsa hot
  | sub hc => exact cutA_omega_sub hot hbig.1 hbig.2 hc
  | arg hsw hc =>
    rcases hside _ _ _ _ rfl rfl (cutA_target_ne_zero hc) with ⟨hlo, hlo'⟩ | ⟨hlo, hlo', hhi⟩
    · exact cutA_omega_arg_high (le_of_le_bool hsw) hot hot' hbig.1 hbig.2 hc hlo hlo'
    · exact cutA_omega_arg_low (le_of_le_bool hsw) hot hot' hbig.1 hbig.2 hc hlo hlo' hhi
  | rest hsw hc => exact cutA_omega_rest (le_of_le_bool hsw) hot hot' hbig.1 hbig.2 hc

/-- Two additions keep the same prefix; only its heads must be above the cut. -/
def Retained (s V X X' : T) : Prop :=
  ∃ P, add V X = app P X ∧ add V X' = app P X' ∧ ∀ q ∈ summands P, s ≤ lev q

/-- A common list of unchanged preceding values, including zero bump terms. -/
def SumTail (s : T) (xs xs' : List T) (X X' : T) : Prop :=
  ∃ l, xs = l ++ [X] ∧ xs' = l ++ [X'] ∧ (∀ t ∈ l, isOT t = true) ∧ Retained s (sumN l) X X'

theorem sum_of_tail {s a0 X X' : T} {xs xs' : List T}
    (hot : isOT X = true) (hot' : isOT X' = true) (hc : CutA s a0 X X')
    (hside : SumTail s xs xs' X X') : CutA s a0 (sumN xs) (sumN xs') := by
  obtain ⟨l, rfl, rfl, hl, P, hP, hP', hheads⟩ := hside
  rw [sumN_snoc, sumN_snoc, sf_ot (isOT_add (isOT_sumN _ hl) hot),
    sf_ot (isOT_add (isOT_sumN _ hl) hot')]
  exact cutA_add_retained hc hP hP' hheads

abbrev Trigger (va acc sb yb : T) : Prop := lt acc yb = true ∧ lt (psi va z z) (psi sb yb z) = true

def StepSide (s a0 va acc sb yb sb' yb' : T) : Prop :=
  (Trigger va acc sb yb ↔ Trigger va acc sb' yb') ∧
  (Trigger va acc sb yb →
    (((split yb (psi (succ sb) z z)).2 = z ∧ (split yb' (psi (succ sb') z z)).2 = z ∧ CutA s a0 yb yb') ∨
     ((split yb (psi (succ sb) z z)).2 ≠ z ∧ (split yb' (psi (succ sb') z z)).2 ≠ z ∧
       (split yb (psi (succ sb) z z)).1 = (split yb' (psi (succ sb') z z)).1)))

theorem step_of_side {s a0 va acc sb yb sb' yb' : T} (hsa : s ≤ a0)
    (hot : isOT (psi sb yb z) = true) (hot' : isOT (psi sb' yb' z) = true)
    (hc : CutA s a0 (psi sb yb z) (psi sb' yb' z))
    (hacc : ∀ q ∈ summands acc, psi sb yb z ≤ q)
    (hside : StepSide s a0 va acc sb yb sb' yb') :
    CutA s a0 (step va acc sb yb z) (step va acc sb' yb' z) := by
  by_cases ht : Trigger va acc sb yb
  · have ht' := hside.1.mp ht
    rw [step, if_pos ht, step, if_pos ht']
    rcases hside.2 ht with ⟨hl, hl', hy⟩ | ⟨hl, hl', hh⟩
    · have he := split_app (psi (succ sb) z z) yb
      have he' := split_app (psi (succ sb') z z) yb'
      rw [hl, app_z_right] at he
      rw [hl', app_z_right] at he'
      rw [H_eq hot, H_eq hot', if_pos hl, if_pos hl', app_z_right, app_z_right, he, he']
      exact hy
    · exact cutA_H_low hot hot' hc hl hl' hh
        (split_prefix_heads (show s ≤ sb from cutsHG_lev (cutA_mem_of_le hsa hc)))
  · have ht' : ¬ Trigger va acc sb' yb' := fun h => ht (hside.1.mpr h)
    rw [step, if_neg ht, step, if_neg ht']
    exact cutA_add_last hsa hc hacc (cutA_acc_heads hsa hc hacc)

theorem cutAN_prefix {s a0 X X' : T} (hc : CutAN s a0 X X') : ∀ P, CutAN s a0 (app P X) (app P X')
  | z => hc
  | psi _ _ c => CutAN.rest (cutAN_prefix hc c)

theorem cutAN_mem_of_le {s a0 X X' : T} (hsa : s ≤ a0) (hc : CutAN s a0 X X') : X' ∈ cutsNSG s X := by
  induction hc with
  | sub h => exact mem_cutsNSG_psi.mpr (Or.inl ⟨_, cutA_mem_of_le hsa h, rfl⟩)
  | arg h => exact mem_cutsNSG_psi.mpr (Or.inr (Or.inl ⟨_, cutA_mem_of_le hsa h, rfl⟩))
  | rest _ ih => exact mem_cutsNSG_psi.mpr (Or.inr (Or.inr ⟨_, ih, rfl⟩))

/-- At the final r-step, the zero-low argument cut must be an inner cut. -/
def RootStepSide (s a0 va acc sb yb sb' yb' : T) : Prop :=
  (Trigger va acc sb yb ↔ Trigger va acc sb' yb') ∧
  (Trigger va acc sb yb →
    (((split yb (psi (succ sb) z z)).2 = z ∧ (split yb' (psi (succ sb') z z)).2 = z ∧ CutAN s a0 yb yb') ∨
     ((split yb (psi (succ sb) z z)).2 ≠ z ∧ (split yb' (psi (succ sb') z z)).2 ≠ z ∧
       (split yb (psi (succ sb) z z)).1 = (split yb' (psi (succ sb') z z)).1)))

theorem stepN_of_side {s a0 va acc sb yb sb' yb' : T} (hsa : s ≤ a0)
    (hot : isOT (psi sb yb z) = true) (hot' : isOT (psi sb' yb' z) = true)
    (hc : CutAN s a0 (psi sb yb z) (psi sb' yb' z))
    (hacc : ∀ q ∈ summands acc, psi sb yb z ≤ q)
    (hside : RootStepSide s a0 va acc sb yb sb' yb') :
    CutAN s a0 (step va acc sb yb z) (step va acc sb' yb' z) := by
  by_cases ht : Trigger va acc sb yb
  · have ht' := hside.1.mp ht
    rw [step, if_pos ht, step, if_pos ht']
    rcases hside.2 ht with ⟨hl, hl', hy⟩ | ⟨hl, hl', hh⟩
    · have he := split_app (psi (succ sb) z z) yb
      have he' := split_app (psi (succ sb') z z) yb'
      rw [hl, app_z_right] at he
      rw [hl', app_z_right] at he'
      rw [H_eq hot, H_eq hot', if_pos hl, if_pos hl', app_z_right, app_z_right, he, he']
      exact hy
    · rw [H_eq hot, H_eq hot', if_neg hl, if_neg hl', ← hh]
      exact cutAN_prefix hc _
  · have ht' : ¬ Trigger va acc sb' yb' := fun h => ht (hside.1.mpr h)
    rw [step, if_neg ht, step, if_neg ht']
    have hle := cutsNSG_le (cutAN_mem_of_le hsa hc)
    rw [add_eq_app_of_ge ⟨sb, yb, rfl⟩ acc hacc,
      add_eq_app_of_ge ⟨sb', yb', rfl⟩ acc (fun q hq => le_trans hle (hacc q hq))]
    exact cutAN_prefix hc acc

structure CountLink (M N : Mat) (a b : Nat) where
  preM : List Nat
  preN : List Nat
  clM : CL M a = preM ++ [b]
  clN : CL N a = preN ++ [b]

structure BumpLink (M N : Mat) (a c : Nat) where
  j : Nat
  childM : j ∈ children M a
  bumpM : col M j = bump M a
  lastM : ∀ d ∈ children M a, d ≤ j
  kidM : c ∈ children M j
  kidLastM : ∀ d ∈ children M j, d ≤ c
  childN : j ∈ children N a
  bumpN : col N j = bump N a
  lastN : ∀ d ∈ children N a, d ≤ j
  kidN : c ∈ children N j
  kidLastN : ∀ d ∈ children N j, d ≤ c

inductive ChainPath (M N : Mat) (k : Nat) : Nat → Prop
  | base : ChainPath M N k k
  | counted {a b} : CountLink M N a b → ChainPath M N k b → ChainPath M N k a
  | bump {a c} : BumpLink M N a c → ChainPath M N k c → ChainPath M N k a

theorem ChainPath.anc {M N : Mat} {k a : Nat} (h : ChainPath M N k a) : Anc0 M a k := by
  induction h with
  | base => exact Anc0.refl _
  | @counted a b e _ ih =>
    have hb : b ∈ CL M a := by rw [e.clM]; simp
    exact (anc0_of_child (cl_mem_children hb)).trans ih
  | bump e _ ih => exact ((anc0_of_child e.childM).trans (anc0_of_child e.kidM)).trans ih

structure CountSide (M N : Mat) (ρ σ : Valn) (s a0 : T) (a b : Nat) (e : CountLink M N a b) : Prop where
  vSame : ρ.v a = σ.v a
  level : s ≤ ρ.v a
  earlier : e.preM.map ρ.o = e.preN.map σ.o
  step : StepSide s a0 (ρ.v a) (spArg (ρ.v a) z (sumN (e.preM.map ρ.o)))
    (ρ.v b) (argT M ρ b) (σ.v b) (argT N σ b)

structure BumpSide (M N : Mat) (ρ σ : Valn) (s : T) (a c : Nat) (e : BumpLink M N a c) : Prop where
  baseSame : vOpt ρ (par M 1 a) = vOpt σ (par N 1 a)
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

structure ChainSide (M N : Mat) (ρ σ : Valn) (s a0 : T) (c0 k : Nat) : Prop where
  counted : ∀ a b (e : CountLink M N a b), Anc0 M c0 a → Anc0 M b k → CountSide M N ρ σ s a0 a b e
  bump : ∀ a c (e : BumpLink M N a c), Anc0 M c0 a → Anc0 M c k → BumpSide M N ρ σ s a c e


/-- Summand order proves the accumulator bound, so it is not a residual. -/
theorem acc_ge_last {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {a b : Nat} {pre : List Nat} (ha : a < M.length) (hcl : CL M a = pre ++ [b]) :
    ∀ q ∈ summands (spArg (ρ.v a) z (sumN (pre.map ρ.o))), ρ.o b ≤ q := by
  obtain ⟨hs, hp⟩ := cl_vals hC hG ha
  rw [hcl, List.map_append, List.map_singleton] at hs hp
  have hsPre : ∀ t ∈ pre.map ρ.o, Single t := fun t ht => hs t (List.mem_append_left _ ht)
  have hpPre := (List.pairwise_append.mp hp).1
  have hge : ∀ t ∈ pre.map ρ.o, ρ.o b ≤ t := by
    intro t ht
    exact (List.pairwise_append.mp hp).2.2 t ht _ (by simp)
  have hbCL : b ∈ CL M a := by rw [hcl]; simp
  have hbM := (mem_children (cl_mem_children hbCL)).2
  have hLs := sumN_dec (pre.map ρ.o) hsPre hpPre
  apply spArg_summands_ge (single_o hC hG hbM).2 (sumN (pre.map ρ.o)) z hLs.1
  · rwa [hLs.2]
  · simp [summands]

theorem counted_link_cut {M N : Mat} {ρ σ : Valn} {s a0 : T}
    (hCM : Cons M ρ) (hGM : Good3 M ρ) (hCN : Cons N σ) (hGN : Good3 N σ) (hsa : s ≤ a0)
    {a b : Nat} (e : CountLink M N a b) (hside : CountSide M N ρ σ s a0 a b e)
    (hc : CutA s a0 (ρ.o b) (σ.o b)) :
    CutA s a0 (ρ.o a) (σ.o a) ∧ CutAN s a0 (ρ.o a) (σ.o a) := by
  have hbCLM : b ∈ CL M a := by rw [e.clM]; simp
  have hbCLN : b ∈ CL N a := by rw [e.clN]; simp
  have hbM := (mem_children (cl_mem_children hbCLM)).2
  have hbN := (mem_children (cl_mem_children hbCLN)).2
  have haM : a < M.length := by have := (mem_children (cl_mem_children hbCLM)).1; omega
  have haN : a < N.length := by have := (mem_children (cl_mem_children hbCLN)).1; omega
  have hoM : ρ.o b = psi (ρ.v b) (argT M ρ b) z := o_cl_eq hCM hGM hbM
  have hoN : σ.o b = psi (σ.v b) (argT N σ b) z := o_cl_eq hCN hGN hbN
  have hc' : CutA s a0 (psi (ρ.v b) (argT M ρ b) z) (psi (σ.v b) (argT N σ b) z) := by
    rwa [hoM, hoN] at hc
  have hacc := acc_ge_last hCM hGM haM e.clM
  rw [hoM] at hacc
  have hotM : isOT (psi (ρ.v b) (argT M ρ b) z) = true := by rw [← hoM]; exact hGM.ot_o b hbM
  have hotN : isOT (psi (σ.v b) (argT N σ b) z) = true := by rw [← hoN]; exact hGN.ot_o b hbN
  have hy : CutA s a0 (argT M ρ a) (argT N σ a) := by
    rw [ACpF.c1_arg_last_step hCM hGM e.clM, ACpF.c1_arg_last_step hCN hGN e.clN,
      ← hside.vSame, ← hside.earlier]
    exact step_of_side hsa hotM hotN hc' hacc hside.step
  unfold argT at hy
  rw [← hside.vSame] at hy
  rw [o_cl_eq hCM hGM haM, o_cl_eq hCN hGN haN, ← hside.vSame]
  exact ⟨CutA.arg ((le_bool_iff _ _).mpr hside.level) hy, CutAN.arg hy⟩

private theorem sum_children_ot {M : Mat} {ρ : Valn} (hG : Good3 M ρ) (j : Nat) :
    isOT (sumN ((children M j).map ρ.o)) = true := by
  apply isOT_sumN
  intro t ht
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
  exact hG.ot_o d (mem_children hd).2

private theorem sum_bumps_ot {M : Mat} {ρ : Valn} (hG : Good3 M ρ) (a : Nat) :
    isOT (sumN (one :: (children M a).map (bumpTerm M ρ a))) = true := by
  apply isOT_sumN
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact isOT_one
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
    exact isOT_bumpTerm hG a d

theorem bump_link_cut {M N : Mat} {ρ σ : Valn} {s a0 : T}
    (hXM : SInvX M) (hXN : SInvX N) (hCM : Cons M ρ) (hGM : Good3 M ρ)
    (hCN : Cons N σ) (hGN : Good3 N σ) (hs : z < s) (hsa : s ≤ a0)
    {a c : Nat} (e : BumpLink M N a c) (hside : BumpSide M N ρ σ s a c e)
    (hc : CutA s a0 (ρ.o c) (σ.o c)) :
    CutA s a0 (ρ.o a) (σ.o a) ∧ CutAN s a0 (ρ.o a) (σ.o a) := by
  have hcM := (mem_children e.kidM).2
  have hcN := (mem_children e.kidN).2
  have haM : a < M.length := by have := mem_children e.childM; omega
  have haN : a < N.length := by have := mem_children e.childN; omega
  have hGoM := sum_children_ot hGM e.j
  have hGoN := sum_children_ot hGN e.j
  have hGc := sum_of_tail (hGM.ot_o c hcM) (hGN.ot_o c hcN) hc hside.grandSum
  have hBWc := omega_of_side hs hsa hGoM hGoN hGc hside.grandOmega
  have hYoM := sum_bumps_ot hGM a
  have hYoN := sum_bumps_ot hGN a
  have hYc := sum_of_tail (isOT_omega hGoM) (isOT_omega hGoN) hBWc hside.bumpSum
  have hBWac := omega_of_side hs hsa hYoM hYoN hYc hside.bumpOmega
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
  have hvc : CutA s a0 (ρ.v a) (σ.v a) := by
    rw [hvM, hvN, ← hside.baseSame]
    exact cutA_add_retained hBWac hP hP' hheads
  obtain ⟨pre, hpre⟩ := ACpF.c1_last_list (children_sorted N a) e.childN e.lastN
  have htop : topped N a = true := by
    have hget : (children N a).getLast? = some e.j := by rw [hpre, List.getLast?_append]; simp
    unfold topped
    rw [hget]
    simpa using e.bumpN
  have hCL := ACpF.cl_nil_of_topped hXN.r0p hXN.z2 hXN.loc.1 hXN.loc.2.1 hXN.loc.2.2.1
    (k := N.length) (c0 := a) le_rfl haN (by simpa only [List.take_length] using htop)
  simp only [List.take_length] at hCL
  have hco := cutA_o_of_v hCM hGM hCN hGN haM haN hCL hvc
  refine ⟨hco, ?_⟩
  rw [o_cl_eq hCM hGM haM, o_cl_eq hCN hGN haN, hCL]
  exact CutAN.sub hvc

theorem ChainPath.cut {M N : Mat} {ρ σ : Valn} {s a0 : T}
    (hXM : SInvX M) (hXN : SInvX N) (hCM : Cons M ρ) (hGM : Good3 M ρ)
    (hCN : Cons N σ) (hGN : Good3 N σ) (hs : z < s) (hsa : s ≤ a0)
    {k c0 a : Nat} (hp : ChainPath M N k a) (hside : ChainSide M N ρ σ s a0 c0 k)
    (ha : Anc0 M c0 a) (hbase : CutA s a0 (ρ.o k) (σ.o k)) :
    CutA s a0 (ρ.o a) (σ.o a) ∧ (a ≠ k → CutAN s a0 (ρ.o a) (σ.o a)) := by
  induction hp with
  | base => exact ⟨hbase, fun hn => False.elim (hn rfl)⟩
  | @counted a b e hp ih =>
    have hbCL : b ∈ CL M a := by rw [e.clM]; simp
    have hab := anc0_of_child (cl_mem_children hbCL)
    have hbcut := (ih (ha.trans hab)).1
    have hcut := counted_link_cut hCM hGM hCN hGN hsa e (hside.counted a b e ha hp.anc) hbcut
    exact ⟨hcut.1, fun _ => hcut.2⟩
  | @bump a c e hp ih =>
    have hac := (anc0_of_child e.childM).trans (anc0_of_child e.kidM)
    have hccut := (ih (ha.trans hac)).1
    have hcut := bump_link_cut hXM hXN hCM hGM hCN hGN hs hsa e (hside.bump a c e ha hp.anc) hccut
    exact ⟨hcut.1, fun _ => hcut.2⟩


structure RootSide (M N : Mat) (ρ σ : Valn) (s a0 : T) (r : Nat) (pre : List Nat) (c0 : Nat) : Prop where
  earlier : pre.map ρ.o = pre.map σ.o
  ordered : ((CL M r).map σ.o).Pairwise (fun a b => b ≤ a)
  step : RootStepSide s a0 (ρ.v r) (spArg (ρ.v r) z (sumN (pre.map ρ.o)))
    (ρ.v c0) (argT M ρ c0) (σ.v c0) (argT N σ c0)

theorem root_cut {M N : Mat} {ρ σ : Valn} {s a0 : T}
    (hCM : Cons M ρ) (hGM : Good3 M ρ) (hCN : Cons N σ) (hGN : Good3 N σ)
    (hMN : M.length ≤ N.length) (hsa : s ≤ a0)
    {r c0 : Nat} {pre : List Nat} (hCL : CL M r = pre ++ [c0])
    (hside : RootSide M N ρ σ s a0 r pre c0) (hc : CutAN s a0 (ρ.o c0) (σ.o c0)) :
    CutAN s a0 (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o)))
      (spArg (ρ.v r) z (sumN ((CL M r).map σ.o))) := by
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hcM := (mem_children (cl_mem_children hcCL)).2
  have hrM : r < M.length := by have := (mem_children (cl_mem_children hcCL)).1; omega
  have hcN : c0 < N.length := by omega
  have hoM : ρ.o c0 = psi (ρ.v c0) (argT M ρ c0) z := o_cl_eq hCM hGM hcM
  have hoN : σ.o c0 = psi (σ.v c0) (argT N σ c0) z := o_cl_eq hCN hGN hcN
  have hotM : isOT (psi (ρ.v c0) (argT M ρ c0) z) = true := by rw [← hoM]; exact hGM.ot_o c0 hcM
  have hotN : isOT (psi (σ.v c0) (argT N σ c0) z) = true := by rw [← hoN]; exact hGN.ot_o c0 hcN
  rw [hoM, hoN] at hc
  have hacc := acc_ge_last hCM hGM hrM hCL
  rw [hoM] at hacc
  obtain ⟨hsM, hpM⟩ := cl_vals hCM hGM hrM
  have hsN : ∀ t ∈ (CL M r).map σ.o, Single t := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    have hdM := (mem_children (cl_mem_children hd)).2
    exact single_o hCN hGN (by omega)
  have hpN := hside.ordered
  have hmapM : (CL M r).map ρ.o = pre.map ρ.o ++ [psi (ρ.v c0) (argT M ρ c0) z] := by
    rw [hCL, List.map_append, List.map_singleton, hoM]
  have hmapN : (CL M r).map σ.o = pre.map σ.o ++ [psi (σ.v c0) (argT N σ c0) z] := by
    rw [hCL, List.map_append, List.map_singleton, hoN]
  rw [hmapM] at hsM hpM
  rw [hmapN] at hsN hpN
  rw [hmapM, hmapN, spArg_snoc hsM hpM, spArg_snoc hsN hpN, ← hside.earlier]
  exact stepN_of_side hsa hotM hotN hc hacc hside.step

/-- Pure path shape: consecutive counted edges or two-edge bump jumps. -/
def C2ChainShape (M : Mat) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧ ChainPath M (G2 M r L n) (q - 1) c0

/-- Only local equalities, branch data, and retained prefixes are left open. -/
def C2ChainSides (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∀ pre c0, CL M r = pre ++ [c0] →
      ChainSide M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) c0 (q - 1) ∧
      RootSide M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) r pre c0

theorem c2QCutB_of_chain {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    (hshape : C2ChainShape M r L q) (hsides : C2ChainSides M ρ r L q) : C2QCutB M ρ r L q := by
  intro n hn σ hCN hGN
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
  have hbase : CutA (qnS M ρ r L q) (ρ.v q) (ρ.o (q - 1)) (σ.o (q - 1)) := by
    have h := chain_base I.r0p I.z2 I.cons I.good hXN.r0p hXN.z2 hCN hGN
      (c := q - 1) (by omega) (by omega) hbaseM hbaseN (s := qnS M ρ r L q) (by rwa [hqm])
    simpa only [hqm] using h
  have hs : z < qnS M ρ r L q := lt_of_le_of_lt (z_le (ρ.v r)) (qnS_gt M ρ r L q)
  have hsa : qnS M ρ r L q ≤ ρ.v q := le_of_lt (qn_vqlt C.std C.ne I hlen hr hq hqr)
  obtain ⟨pre, c0, hCL, hne, hpath⟩ := hshape n hn
  obtain ⟨hside, hroot⟩ := hsides n hn σ hCN hGN pre c0 hCL
  have hc0 := (hpath.cut hXM hXN I.cons I.good hCN hGN hs hsa hside (Anc0.refl _) hbase).2 hne
  exact root_cut I.cons I.good hCN hGN hMN hsa hCL hroot hc0

end Ytosk.AC2

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF

theorem hCutB_of_chain
    (hPath : T2AtV3 (fun M ρ => C2At (fun M _ r L q => C2ChainShape M r L q) M ρ))
    (hSide : T2AtV3 (fun M ρ => C2At C2ChainSides M ρ)) : T2AtV3 (fun M ρ => C2At C2QCutB M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu
  exact c2QCutB_of_chain C hlen hr hq hqr hncl
    (hPath M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)
    (hSide M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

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
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22Q M ρ))
    (hC2Path : T2AtV3 (fun M ρ => AC2.C2At (fun M _ r L q => AC2.C2ChainShape M r L q) M ρ))
    (hC2Side : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainSides M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2Path hC2Side hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res48
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res47 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21
    (AC2.hC2R4_of_cutB (AC2.hCutB_of_chain hC2Path hC2Side)) hInL hP
    hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res58
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res57 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21
    (AC2.hC2R4_of_cutB (AC2.hCutB_of_chain hC2Path hC2Side)) hInL hP
    hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF


#print axioms Ytosk.AC2.cutA_target_ne_zero
#print axioms Ytosk.AC2.omega_of_side
#print axioms Ytosk.AC2.sum_of_tail
#print axioms Ytosk.AC2.step_of_side
#print axioms Ytosk.AC2.cutAN_prefix
#print axioms Ytosk.AC2.cutAN_mem_of_le
#print axioms Ytosk.AC2.stepN_of_side
#print axioms Ytosk.AC2.ChainPath.anc
#print axioms Ytosk.AC2.acc_ge_last
#print axioms Ytosk.AC2.counted_link_cut
#print axioms Ytosk.AC2.bump_link_cut
#print axioms Ytosk.AC2.ChainPath.cut
#print axioms Ytosk.AC2.root_cut
#print axioms Ytosk.AC2.c2QCutB_of_chain
#print axioms Ytosk.AC2.hCutB_of_chain
#print axioms Ytosk.V3Main.SeedPF.translation_order_res48
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res58
