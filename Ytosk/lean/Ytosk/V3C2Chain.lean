import Ytosk.V3AC2QCutB
import Ytosk.V3C1Keep

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF

/-- An upgrade to the next column has a leaf as its source. -/
theorem chain_o_upg_next {M : Mat} {ρ : Valn} (hR0 : R0P M) (hZ2 : Z2 M)
    (hC : Cons M ρ) (hG : Good3 M ρ) {c : Nat} (hc : c < M.length)
    (hu : upg M c = some (c + 1)) : ρ.o c = psi (ρ.v (c + 1)) z z := by
  have hleaf : children M c = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d hd
    have he := leaf_of_upg_next hR0 hu d (anc0_of_child hd)
    have := (mem_children hd).1
    omega
  have hc1 := (upg_e12 hu).1
  have hc2 : entry M 2 c = 0 := by have := (upg_e12 hu).2; have := hZ2 c; omega
  have hv := v_upg_eq hC hc hc1 hc2 hu (vOpt_ot hG hc)
    (fun j _ _ d hd => hG.ot_o d (mem_children hd).2)
  rw [o_cl_eq hC hG hc, show CL M c = [] by simp [CL, hleaf], hv]
  rfl

/-- The base cut needs only the two next-column upgrades and the new q-value. -/
theorem chain_base {M N : Mat} {ρ σ : Valn}
    (hR0M : R0P M) (hZ2M : Z2 M) (hCM : Cons M ρ) (hGM : Good3 M ρ)
    (hR0N : R0P N) (hZ2N : Z2 N) (hCN : Cons N σ) (hGN : Good3 N σ)
    {c : Nat} (hcM : c < M.length) (hcN : c < N.length)
    (huM : upg M c = some (c + 1)) (huN : upg N c = some (c + 1)) {s : T}
    (hvs : σ.v (c + 1) = s) : CutA s (ρ.v (c + 1)) (ρ.o c) (σ.o c) := by
  rw [chain_o_upg_next hR0M hZ2M hCM hGM hcM huM,
    chain_o_upg_next hR0N hZ2N hCN hGN hcN huN, hvs]
  exact CutA.here

/-- CutA truncates the old tail at its cut position. -/
theorem cutA_old_tail {s a0 h t : T} (hc : CutA s a0 h t) (tail : T) :
    CutA s a0 (app h tail) t := by
  induction hc with
  | here => exact CutA.here
  | sub h => exact CutA.sub h
  | arg hsa h => exact CutA.arg hsa h
  | rest hsa _ ih => exact CutA.rest hsa ih

/-- An unchanged prefix can be carried when its subscripts are at least the cut level. -/
theorem cutA_prefix {s a0 h t : T} (hc : CutA s a0 h t) :
    ∀ P, (∀ q ∈ summands P, s ≤ lev q) → CutA s a0 (app P h) (app P t)
  | z, _ => hc
  | psi a x c, hP => by
    have hsa : s ≤ a := hP (psi a x z) (by simp [summands])
    apply CutA.rest ((le_bool_iff _ _).mpr hsa)
    exact cutA_prefix hc c (fun q hq => hP q (by simp [summands, hq]))

/-- The fixed-subscript cut is decreasing whenever its replacement subscript is decreasing. -/
theorem cutA_mem_of_le {s a0 h t : T} (hsa : s ≤ a0) (hc : CutA s a0 h t) : t ∈ cutsHG s h := by
  induction hc with
  | here => exact mem_cutsHG_psi.mpr (Or.inl ⟨(le_bool_iff _ _).mpr hsa, rfl⟩)
  | sub _ ih => exact mem_cutsHG_psi.mpr (Or.inr (Or.inl ⟨_, ih, rfl⟩))
  | arg hsa _ ih => exact mem_cutsHG_psi.mpr (Or.inr (Or.inr (Or.inl ⟨hsa, _, ih, rfl⟩)))
  | rest hsa _ ih => exact mem_cutsHG_psi.mpr (Or.inr (Or.inr (Or.inr ⟨hsa, _, ih, rfl⟩)))

theorem cutA_le {s a0 h t : T} (hsa : s ≤ a0) (hc : CutA s a0 h t) : t ≤ h :=
  cutsHG_le (cutA_mem_of_le hsa hc)

/-- A single cut at the last summand passes through a nonabsorbing add. -/
theorem cutA_add_last {s a0 sb yb sb' yb' acc : T} (hsa : s ≤ a0)
    (hc : CutA s a0 (psi sb yb z) (psi sb' yb' z))
    (hacc : ∀ q ∈ summands acc, psi sb yb z ≤ q)
    (hheads : ∀ q ∈ summands acc, s ≤ lev q) :
    CutA s a0 (add acc (psi sb yb z)) (add acc (psi sb' yb' z)) := by
  rw [add_eq_app_of_ge ⟨sb, yb, rfl⟩ acc hacc,
    add_eq_app_of_ge ⟨sb', yb', rfl⟩ acc (fun q hq => le_trans (cutA_le hsa hc) (hacc q hq))]
  exact cutA_prefix hc acc hheads

/-- Counted edge, non-trigger on both sides; the accumulator is unchanged. -/
theorem cutA_step_nontrigger {s a0 va sb yb sb' yb' acc : T} (hsa : s ≤ a0) (hsva : s ≤ va)
    (hc : CutA s a0 (psi sb yb z) (psi sb' yb' z))
    (hacc : ∀ q ∈ summands acc, psi sb yb z ≤ q)
    (hheads : ∀ q ∈ summands acc, s ≤ lev q)
    (htr : ¬ (lt acc yb = true ∧ lt (psi va z z) (psi sb yb z) = true))
    (htr' : ¬ (lt acc yb' = true ∧ lt (psi va z z) (psi sb' yb' z) = true)) :
    CutA s a0 (psi va (step va acc sb yb z) z) (psi va (step va acc sb' yb' z) z) := by
  rw [step, if_neg htr, step, if_neg htr']
  exact CutA.arg ((le_bool_iff _ _).mpr hsva) (cutA_add_last hsa hc hacc hheads)

/-- Triggered edge with nonzero low parts and an unchanged high prefix. -/
theorem cutA_H_low {s a0 sb yb sb' yb' : T}
    (hOT : isOT (psi sb yb z) = true) (hOT' : isOT (psi sb' yb' z) = true)
    (hc : CutA s a0 (psi sb yb z) (psi sb' yb' z))
    (hlo : (split yb (psi (succ sb) z z)).2 ≠ z)
    (hlo' : (split yb' (psi (succ sb') z z)).2 ≠ z)
    (hhi : (split yb (psi (succ sb) z z)).1 = (split yb' (psi (succ sb') z z)).1)
    (hheads : ∀ q ∈ summands (split yb (psi (succ sb) z z)).1, s ≤ lev q) :
    CutA s a0 (H sb yb) (H sb' yb') := by
  rw [H_eq hOT, H_eq hOT', if_neg hlo, if_neg hlo', ← hhi]
  exact cutA_prefix hc _ hheads

/-- Triggered counted edge, in the stable nonzero-low branch of H. -/
theorem cutA_step_trigger_low {s a0 va sb yb sb' yb' acc : T} (hsva : s ≤ va)
    (hOT : isOT (psi sb yb z) = true) (hOT' : isOT (psi sb' yb' z) = true)
    (hc : CutA s a0 (psi sb yb z) (psi sb' yb' z))
    (hlo : (split yb (psi (succ sb) z z)).2 ≠ z)
    (hlo' : (split yb' (psi (succ sb') z z)).2 ≠ z)
    (hhi : (split yb (psi (succ sb) z z)).1 = (split yb' (psi (succ sb') z z)).1)
    (hheads : ∀ q ∈ summands (split yb (psi (succ sb) z z)).1, s ≤ lev q)
    (htr : lt acc yb = true ∧ lt (psi va z z) (psi sb yb z) = true)
    (htr' : lt acc yb' = true ∧ lt (psi va z z) (psi sb' yb' z) = true) :
    CutA s a0 (psi va (step va acc sb yb z) z) (psi va (step va acc sb' yb' z) z) := by
  rw [step, if_pos htr, step, if_pos htr']
  exact CutA.arg ((le_bool_iff _ _).mpr hsva) (cutA_H_low hOT hOT' hc hlo hlo' hhi hheads)


/-- A large split prefix automatically has subscripts above the cut level. -/
theorem split_prefix_heads {s w b : T} (hsw : s ≤ w) :
    ∀ q ∈ summands (split b (psi (succ w) z z)).1, s ≤ lev q := by
  intro q hq
  have hge := not_lt.mp (split_fst_ge (psi (succ w) z z) b q hq)
  obtain ⟨a, x, rfl⟩ := mem_summands hq
  have hsub := psi_le_sub hge
  exact le_trans hsw (le_trans (le_of_lt (lt_succ_self w)) hsub)

/-- The accumulator head bound follows from decrease and the old last summand. -/
theorem cutA_acc_heads {s a0 sb yb sb' yb' acc : T} (hsa : s ≤ a0)
    (hc : CutA s a0 (psi sb yb z) (psi sb' yb' z))
    (hacc : ∀ q ∈ summands acc, psi sb yb z ≤ q) :
    ∀ q ∈ summands acc, s ≤ lev q := by
  have hsb : s ≤ sb := cutsHG_lev (cutA_mem_of_le hsa hc)
  intro q hq
  have hge := hacc q hq
  obtain ⟨a, x, rfl⟩ := mem_summands hq
  exact le_trans hsb (psi_le_sub hge)

/-- Counted non-trigger edge with just the old accumulator bound. -/
theorem counted_nontrigger {s a0 va sb yb sb' yb' acc : T} (hsa : s ≤ a0) (hsva : s ≤ va)
    (hc : CutA s a0 (psi sb yb z) (psi sb' yb' z))
    (hacc : ∀ q ∈ summands acc, psi sb yb z ≤ q)
    (htr : ¬ (lt acc yb = true ∧ lt (psi va z z) (psi sb yb z) = true))
    (htr' : ¬ (lt acc yb' = true ∧ lt (psi va z z) (psi sb' yb' z) = true)) :
    CutA s a0 (psi va (step va acc sb yb z) z) (psi va (step va acc sb' yb' z) z) :=
  cutA_step_nontrigger hsa hsva hc hacc (cutA_acc_heads hsa hc hacc) htr htr'

/-- Triggered edge with stable high prefix and both low parts nonzero. -/
theorem counted_trigger_low {s a0 va sb yb sb' yb' acc : T} (hsa : s ≤ a0) (hsva : s ≤ va)
    (hOT : isOT (psi sb yb z) = true) (hOT' : isOT (psi sb' yb' z) = true)
    (hc : CutA s a0 (psi sb yb z) (psi sb' yb' z))
    (hlo : (split yb (psi (succ sb) z z)).2 ≠ z)
    (hlo' : (split yb' (psi (succ sb') z z)).2 ≠ z)
    (hhi : (split yb (psi (succ sb) z z)).1 = (split yb' (psi (succ sb') z z)).1)
    (htr : lt acc yb = true ∧ lt (psi va z z) (psi sb yb z) = true)
    (htr' : lt acc yb' = true ∧ lt (psi va z z) (psi sb' yb' z) = true) :
    CutA s a0 (psi va (step va acc sb yb z) z) (psi va (step va acc sb' yb' z) z) :=
  cutA_step_trigger_low hsva hOT hOT' hc hlo hlo' hhi
    (split_prefix_heads (show s ≤ sb from cutsHG_lev (cutA_mem_of_le hsa hc))) htr htr'

/-- Both zero-low trigger branches reduce to an argument cut. -/
theorem counted_trigger_high {s a0 va sb yb sb' yb' acc : T} (hsva : s ≤ va)
    (hOT : isOT (psi sb yb z) = true) (hOT' : isOT (psi sb' yb' z) = true)
    (hc : CutA s a0 yb yb')
    (hlo : (split yb (psi (succ sb) z z)).2 = z)
    (hlo' : (split yb' (psi (succ sb') z z)).2 = z)
    (htr : lt acc yb = true ∧ lt (psi va z z) (psi sb yb z) = true)
    (htr' : lt acc yb' = true ∧ lt (psi va z z) (psi sb' yb' z) = true) :
    CutA s a0 (psi va (step va acc sb yb z) z) (psi va (step va acc sb' yb' z) z) := by
  have he := split_app (psi (succ sb) z z) yb
  have he' := split_app (psi (succ sb') z z) yb'
  rw [hlo, app_z_right] at he
  rw [hlo', app_z_right] at he'
  rw [step, if_pos htr, step, if_pos htr', H_eq hOT, H_eq hOT', if_pos hlo, if_pos hlo', app_z_right,
    app_z_right, he, he']
  exact CutA.arg ((le_bool_iff _ _).mpr hsva) hc

/-- Omega carries a cut of its remainder when its head and head argument stay fixed. -/
theorem cutA_omega_rest {s a0 w b c c' : T} (hsw : s ≤ w)
    (hOT : isOT (psi w b c) = true) (hOT' : isOT (psi w b c') = true)
    (hbig : ¬ psi w b c < E0) (hbig' : ¬ psi w b c' < E0)
    (hc : CutA s a0 c c') : CutA s a0 (omega (psi w b c)) (omega (psi w b c')) := by
  rw [Ytosk.omega_big hOT hbig, Ytosk.omega_big hOT' hbig']
  apply CutA.arg ((le_bool_iff _ _).mpr hsw)
  by_cases hlo : (split b (psi (succ w) z z)).2 = z
  · rw [if_pos hlo, if_pos hlo]
    exact cutA_prefix hc _ (split_prefix_heads hsw)
  · rw [if_neg hlo, if_neg hlo]
    exact cutA_prefix (CutA.rest ((le_bool_iff _ _).mpr hsw) hc) _ (split_prefix_heads hsw)

/-- Omega carries an argument cut in the stable zero-low branch. -/
theorem cutA_omega_arg_high {s a0 w b b' c : T} (hsw : s ≤ w)
    (hOT : isOT (psi w b c) = true) (hOT' : isOT (psi w b' z) = true)
    (hbig : ¬ psi w b c < E0) (hbig' : ¬ psi w b' z < E0)
    (hc : CutA s a0 b b')
    (hlo : (split b (psi (succ w) z z)).2 = z)
    (hlo' : (split b' (psi (succ w) z z)).2 = z) :
    CutA s a0 (omega (psi w b c)) (omega (psi w b' z)) := by
  have he := split_app (psi (succ w) z z) b
  have he' := split_app (psi (succ w) z z) b'
  rw [hlo, app_z_right] at he
  rw [hlo', app_z_right] at he'
  rw [Ytosk.omega_big hOT hbig, Ytosk.omega_big hOT' hbig', if_pos hlo, if_pos hlo', he, he', app_z_right]
  exact CutA.arg ((le_bool_iff _ _).mpr hsw) (cutA_old_tail hc c)

/-- Omega carries an argument cut with nonzero low parts and a fixed high prefix. -/
theorem cutA_omega_arg_low {s a0 w b b' c : T} (hsw : s ≤ w)
    (hOT : isOT (psi w b c) = true) (hOT' : isOT (psi w b' z) = true)
    (hbig : ¬ psi w b c < E0) (hbig' : ¬ psi w b' z < E0)
    (hc : CutA s a0 b b')
    (hlo : (split b (psi (succ w) z z)).2 ≠ z)
    (hlo' : (split b' (psi (succ w) z z)).2 ≠ z)
    (hhi : (split b (psi (succ w) z z)).1 = (split b' (psi (succ w) z z)).1) :
    CutA s a0 (omega (psi w b c)) (omega (psi w b' z)) := by
  rw [Ytosk.omega_big hOT hbig, Ytosk.omega_big hOT' hbig', if_neg hlo, if_neg hlo', ← hhi]
  exact CutA.arg ((le_bool_iff _ _).mpr hsw)
    (cutA_prefix (CutA.arg ((le_bool_iff _ _).mpr hsw) hc) _ (split_prefix_heads hsw))

/-- A cut of the head subscript is still a subscript cut after omega normalization. -/
theorem cutA_omega_sub {s a0 w w' b c : T}
    (hOT : isOT (psi w b c) = true)
    (hbig : ¬ psi w b c < E0) (hbig' : ¬ psi w' z z < E0)
    (hc : CutA s a0 w w') : CutA s a0 (omega (psi w b c)) (omega (psi w' z z)) := by
  rw [Ytosk.omega_big hOT hbig, omega_Om hbig']
  exact CutA.sub hc


/-- The same retained prefix is the exact side condition for adding on the left. -/
theorem cutA_add_retained {s a0 h t V P : T} (hc : CutA s a0 h t)
    (hold : add V h = app P h) (hnew : add V t = app P t)
    (hheads : ∀ q ∈ summands P, s ≤ lev q) : CutA s a0 (add V h) (add V t) := by
  rw [hold, hnew]
  exact cutA_prefix hc P hheads

/-- The final summand of a normalized sum carries a cut through a common retained prefix. -/
theorem cutA_sum_last {s a0 h t P : T} {l : List T}
    (hl : ∀ u ∈ l, Single u) (hh : Single h) (ht : Single t) (hc : CutA s a0 h t)
    (hold : add (sumN l) h = app P h) (hnew : add (sumN l) t = app P t)
    (hheads : ∀ q ∈ summands P, s ≤ lev q) :
    CutA s a0 (sumN (l ++ [h])) (sumN (l ++ [t])) := by
  rw [sumN_snoc_ot hl hh, sumN_snoc_ot hl ht]
  exact cutA_add_retained hc hold hnew hheads

/-- A cut in v becomes a subscript cut in o; no bound s <= v is required. -/
theorem cutA_o_of_v {M N : Mat} {ρ σ : Valn}
    (hCM : Cons M ρ) (hGM : Good3 M ρ) (hCN : Cons N σ) (hGN : Good3 N σ)
    {i : Nat} (hiM : i < M.length) (hiN : i < N.length) (hCLN : CL N i = [])
    {s a0 : T} (hc : CutA s a0 (ρ.v i) (σ.v i)) : CutA s a0 (ρ.o i) (σ.o i) := by
  rw [o_cl_eq hCM hGM hiM, o_cl_eq hCN hGN hiN, hCLN]
  exact CutA.sub hc

/-- Without split stability, omega need not preserve even a standard argument cut. -/
theorem omega_cut_switch_example :
    isOT (psi one (psi (succ one) z z) z) = true ∧
    isOT (psi one (psi one z z) z) = true ∧
    CutA one (succ one) (psi one (psi (succ one) z z) z) (psi one (psi one z z) z) ∧
    ¬ CutA one (succ one) (omega (psi one (psi (succ one) z z) z))
      (omega (psi one (psi one z z) z)) := by
  refine ⟨by decide, by decide, CutA.arg (by decide) CutA.here, ?_⟩
  change ¬ CutA one (succ one) (psi one (psi (succ one) z z) z)
    (psi one (psi one (psi one z z) z) z)
  intro h
  cases h with
  | arg _ h => cases h


/-- A positive head subscript puts a term above E0. -/
theorem big_of_pos_lev {t : T} (h : z < lev t) : ¬ t < E0 := by
  cases t with
  | z => exact False.elim (lt_irrefl _ h)
  | psi a b c =>
    intro hl
    have ha := psi_le_sub (le_of_lt hl)
    exact (not_lt.mpr ha) h

/-- At positive cut level both endpoints of CutA are in the large omega branch. -/
theorem cutA_big {s a0 h t : T} (hs : z < s) (hsa : s ≤ a0) (hc : CutA s a0 h t) :
    (¬ h < E0) ∧ (¬ t < E0) := by
  have hmem := cutA_mem_of_le hsa hc
  exact ⟨big_of_pos_lev (lt_of_lt_of_le hs (cutsHG_lev hmem)),
    big_of_pos_lev (lt_of_lt_of_le hs (cutsHG_lev_cut hmem))⟩

/-- Omega preserves a cut at the top node at positive cut level. -/
theorem cutA_omega_here {s a0 b c : T} (hs : z < s) (hsa : s ≤ a0)
    (hOT : isOT (psi a0 b c) = true) :
    CutA s a0 (omega (psi a0 b c)) (omega (psi s z z)) := by
  have hb := cutA_big hs hsa (show CutA s a0 (psi a0 b c) (psi s z z) from CutA.here)
  rw [Ytosk.omega_big hOT hb.1, omega_Om hb.2]
  exact CutA.here

end Ytosk.AC2




#print axioms Ytosk.AC2.chain_o_upg_next
#print axioms Ytosk.AC2.chain_base
#print axioms Ytosk.AC2.cutA_old_tail
#print axioms Ytosk.AC2.cutA_prefix
#print axioms Ytosk.AC2.cutA_mem_of_le
#print axioms Ytosk.AC2.cutA_le
#print axioms Ytosk.AC2.cutA_add_last
#print axioms Ytosk.AC2.cutA_step_nontrigger
#print axioms Ytosk.AC2.cutA_H_low
#print axioms Ytosk.AC2.cutA_step_trigger_low

#print axioms Ytosk.AC2.counted_nontrigger
#print axioms Ytosk.AC2.counted_trigger_low
#print axioms Ytosk.AC2.counted_trigger_high
#print axioms Ytosk.AC2.cutA_omega_rest
#print axioms Ytosk.AC2.cutA_omega_arg_high
#print axioms Ytosk.AC2.cutA_omega_arg_low
#print axioms Ytosk.AC2.cutA_omega_sub

#print axioms Ytosk.AC2.cutA_add_retained
#print axioms Ytosk.AC2.cutA_sum_last
#print axioms Ytosk.AC2.cutA_o_of_v
#print axioms Ytosk.AC2.omega_cut_switch_example

#print axioms Ytosk.AC2.cutA_big
#print axioms Ytosk.AC2.cutA_omega_here

#print axioms Ytosk.AC2.split_prefix_heads
#print axioms Ytosk.AC2.cutA_acc_heads
#print axioms Ytosk.AC2.big_of_pos_lev
