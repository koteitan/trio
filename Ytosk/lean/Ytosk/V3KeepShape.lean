import Ytosk.V3KeepUpgS

namespace Ytosk.AT1
open T Classical WfExQ1 WfExQ2 V3Main

/-- Equal o-subscripts identify the v-values, independently of the trigger. -/
theorem keep_v_eq {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i c : Nat} {y : T} (hc : c < M.length) (ho : ρ.o c = psi (ρ.v i) y z) :
    ρ.v c = ρ.v i := by
  have he := o_cl_eq hC hG hc
  rw [ho] at he
  exact (T.psi.inj he).1.symm

theorem keep_row_le {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {i c : Nat} {y : T} (hc : c ∈ children M i) (ho : ρ.o c = psi (ρ.v i) y z) :
    entry M 1 c ≤ entry M 1 i := by
  by_contra hn
  have hp1 := par1_of_child (mem_children_iff.mp hc).2 (show entry M 1 i < entry M 1 c by omega)
  have hlt := v_par1_lt hC hG hR (rk false c) c i le_rfl (mem_children hc).2 (by omega) hp1
  rw [keep_v_eq hC hG (mem_children hc).2 ho] at hlt
  exact lt_irrefl _ hlt

/-- Row 2 of the counted child is zero even before KeepShapeR is known. -/
theorem keep_child_row2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hJ : RowJ M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {i c : Nat} {y : T} (hc : c ∈ children M i) (hcnt : Counted M i c)
    (ho : ρ.o c = psi (ρ.v i) y z) : entry M 2 c = 0 := by
  by_contra hn
  have h2 : entry M 2 c = 1 := by have := hX.z2 c; omega
  have hlo := hJ c i hn (mem_children_iff.mp hc).2
  have hhi := keep_row_le hC hG hR hc ho
  apply hcnt.1
  rw [entry_col M c, hX.r0p c i (mem_children_iff.mp hc).2,
    show entry M 1 c = entry M 1 i by omega, h2]
  rfl

/-- A nonzero argument supplies the next child and protects the next column. -/
theorem keep_next_child {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i c : Nat} {y : T} (hc : c ∈ children M i) (ho : ρ.o c = psi (ρ.v i) y z) (hy : y ≠ z) :
    c + 1 < M.length ∧ par M 0 (c + 1) = some c := by
  have hnon : children M c ≠ [] := by
    intro he
    have hoc := o_cl_eq hC hG (mem_children hc).2
    have hCL : CL M c = [] := by simp [CL, he]
    rw [hCL] at hoc
    exact hy (T.psi.inj (ho.symm.trans hoc)).2.1
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hnon
  exact ⟨by have := mem_children hd; omega,
    child_succ (anc0_of_child hd) (Nat.ne_of_lt (mem_children hd).1)⟩

/-- A lower-row child with an upgrade has strictly smaller value than its parent. -/
theorem lower_upg_v_lt {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hJ : RowJ M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {i c k : Nat} (hc : c ∈ children M i) (hrow : entry M 1 c < entry M 1 i)
    (hnext : par M 0 (c + 1) = some c) (hn : c + 1 < M.length) (hu : upg M c = some k) :
    ρ.v c < ρ.v i := by
  have hcM := (mem_children hc).2
  have hic := (mem_children hc).1
  have hiM : i < M.length := by omega
  have hpc := (mem_children_iff.mp hc).2
  have hAc := anc0_of_child hc
  obtain ⟨m, hm, hpk, hek, hcase⟩ := upg_facts hu
  have hmc := anc0_of_par M 1 m c hm
  have hml := par_lt M 1 c m hm
  have hmi : Anc0 M m i := anc0_par hmc (by omega) hpc
  have hmi' : m < i := by
    have := hmi.le
    have he := par1_entry_lt hm
    by_contra hn'; have hmie : m = i := by omega
    rw [hmie] at he; omega
  have hkc : Anc0 M k c ∧ k < c := by
    rcases hcase with he | hA
    · subst k
      have hpar := hpk
      rw [hnext] at hpar
      have heq := Option.some.inj hpar
      omega
    · exact hA
  have hki : Anc0 M k i := by
    rcases anc0_total hkc.1 hAc with h | h
    · exact h
    · by_cases hik : i = k
      · rw [hik]; exact Anc0.refl _
      · have := (anc0_par h hik hpk).le
        omega
  have hki' : k < i := by
    have := hki.le
    by_contra hn'
    have heq : k = i := by omega
    rw [heq] at hek
    omega
  obtain ⟨p, hp, hkp, hAkp⟩ := par1_near hki (by omega) (by omega)
  have hpi := anc0_of_par M 1 p i hp
  have hpl := par_lt M 1 i p hp
  have hpcA : Anc0 M p c := hpi.trans hAc
  have hVkVp := (upg_anc_spine hX.r0p hX.z2 (uab_of_bumpLeaf hX.loc.2.2.2)
    hX.loc.2.2.1 hJ hC hG hR hcM hu hkc.1 hkc.2 p hAkp hpcA (by omega)).2
  have hVpi := v_par1_lt hC hG hR (rk false i) i p le_rfl hiM (by omega) hp
  have hc2 : entry M 2 c = 0 := by have := upg_e12 hu; have := hX.z2 c; omega
  have hvc := v_upg_eq hC hcM (by have := upg_e12 hu; tauto) hc2 hu (vOpt_ot hG hcM)
    (fun j _ _ d hd => hG.ot_o d (mem_children hd).2)
  rw [hvc]
  exact lt_of_le_of_lt hVkVp hVpi

/-- Case A can only survive if the child has no upgrade. -/
theorem keep_lower_upg_none {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hJ : RowJ M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {i c : Nat} {y : T} (hc : c ∈ children M i) (ho : ρ.o c = psi (ρ.v i) y z) (hy : y ≠ z)
    (hrow : entry M 1 c < entry M 1 i) : upg M c = none := by
  cases hu : upg M c with
  | none => rfl
  | some k =>
    obtain ⟨hn, hnext⟩ := keep_next_child hC hG hc ho hy
    have hlt := lower_upg_v_lt hX hJ hC hG hR hc hrow hnext hn hu
    rw [keep_v_eq hC hG (mem_children hc).2 ho] at hlt
    exact False.elim (lt_irrefl _ hlt)

/-- FC3 makes a keep frame at the first counted child have a limit subscript. -/
theorem keep_first_limit {M : Mat} {ρ : Valn} (hF : FC3 M ρ)
    {i c : Nat} {R : List Nat} {y : T} (hi : i < M.length) (hCL : CL M i = c :: R)
    (ho : ρ.o c = psi (ρ.v i) y z) (hy : y ≠ z)
    (hlo : (split y (psi (succ (ρ.v i)) z z)).2 = z) :
    ρ.v i ≠ z ∧ last (ρ.v i) ≠ one := by
  have hhi : (split y (psi (succ (ρ.v i)) z z)).1 ≠ z := by
    have he := split_app (psi (succ (ρ.v i)) z z) y
    rw [hlo, app_z_right] at he
    rwa [he]
  have ht : psi (ρ.v i) z z < psi (ρ.v i) y z := by
    apply T.psi_lt_psi.mpr
    exact Or.inr (Or.inl ⟨rfl, by cases y <;> simp_all⟩)
  exact (hF i hi c R hCL (ρ.v i) y ho hy ht hhi).1 rfl

/-- First-child keep frames necessarily have an upgrade, before its target is identified. -/
theorem keep_first_upg {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hJ : RowJ M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk) (hF : FC3 M ρ)
    {i c : Nat} {R : List Nat} {y : T} (hi : i < M.length) (hCL : CL M i = c :: R)
    (ho : ρ.o c = psi (ρ.v i) y z) (hy : y ≠ z)
    (hlo : (split y (psi (succ (ρ.v i)) z z)).2 = z) : ∃ k, upg M c = some k := by
  have hcCL : c ∈ CL M i := by rw [hCL]; simp
  have hc := cl_mem_children hcCL
  have hcM := (mem_children hc).2
  have hcnt : Counted M i c := by simpa [CL] using (List.mem_filter.mp hcCL).2
  have hlim := keep_first_limit hF hi hCL ho hy hlo
  have hvc := keep_v_eq hC hG hcM ho
  have hc1 : entry M 1 c ≠ 0 := by
    intro he
    have hz := v_z_of_e1 hC hcM he
    rw [hvc] at hz
    exact hlim.1 hz
  have hc2 := keep_child_row2 hX hJ hC hG hR hc hcnt ho
  cases hu : upg M c with
  | some k => exact ⟨k, rfl⟩
  | none =>
    have hv := (hC c hcM).2
    unfold vRhs at hv
    rw [if_neg hc1, if_pos hc2, hu] at hv
    have hmot := vOpt_ot hG hcM
    change ρ.v c = sf (add (vOpt ρ (par M 1 c)) one) at hv
    rw [sf_ot (isOT_add hmot isOT_one), add_one_eq_succ hmot] at hv
    have hl : last (ρ.v i) = one := by rw [← hvc, hv, last_succ]
    exact False.elim (hlim.2 hl)

/-- Case A is excluded at the first counted child. -/
theorem keep_first_row_eq {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hJ : RowJ M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk) (hF : FC3 M ρ)
    {i c : Nat} {R : List Nat} {y : T} (hi : i < M.length) (hCL : CL M i = c :: R)
    (ho : ρ.o c = psi (ρ.v i) y z) (hy : y ≠ z)
    (hlo : (split y (psi (succ (ρ.v i)) z z)).2 = z) : entry M 1 c = entry M 1 i := by
  have hcCL : c ∈ CL M i := by rw [hCL]; simp
  have hc := cl_mem_children hcCL
  have hle := keep_row_le hC hG hR hc ho
  by_contra hne
  have hu := keep_lower_upg_none hX hJ hC hG hR hc ho hy (by omega)
  obtain ⟨k, hk⟩ := keep_first_upg hX hJ hC hG hR hF hi hCL ho hy hlo
  rw [hu] at hk
  cases hk


/-- In the remaining part of case A, equality can only be zero or end in one. -/
theorem keep_lower_value_shape {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hJ : RowJ M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {i c : Nat} {y : T} (hc : c ∈ children M i) (hcnt : Counted M i c)
    (ho : ρ.o c = psi (ρ.v i) y z) (hy : y ≠ z) (hrow : entry M 1 c < entry M 1 i) :
    ρ.v i = z ∨ last (ρ.v i) = one := by
  have hcM := (mem_children hc).2
  have hvc := keep_v_eq hC hG hcM ho
  by_cases hc1 : entry M 1 c = 0
  · exact Or.inl (hvc.symm.trans (v_z_of_e1 hC hcM hc1))
  have hc2 := keep_child_row2 hX hJ hC hG hR hc hcnt ho
  have hu := keep_lower_upg_none hX hJ hC hG hR hc ho hy hrow
  have hv := (hC c hcM).2
  unfold vRhs at hv
  rw [if_neg hc1, if_pos hc2, hu] at hv
  have hmot := vOpt_ot hG hcM
  change ρ.v c = sf (add (vOpt ρ (par M 1 c)) one) at hv
  rw [sf_ot (isOT_add hmot isOT_one), add_one_eq_succ hmot] at hv
  exact Or.inr (by rw [← hvc, hv, last_succ])

/-- In case B an upgrade of the nonleaf child is also an upgrade of its parent. -/
theorem same_zero_parent_upg {M : Mat} (hR0 : R0P M)
    {i c k : Nat} (hc : c ∈ children M i) (he1 : entry M 1 c = entry M 1 i)
    (he2i : entry M 2 i = 0) (hnext : par M 0 (c + 1) = some c) (hn : c + 1 < M.length)
    (hu : upg M c = some k) : Anc0 M k i ∧ k < i ∧ upg M i = some k := by
  have hic := (mem_children hc).1
  have hcM := (mem_children hc).2
  have hpc := (mem_children_iff.mp hc).2
  have hAc := anc0_of_child hc
  obtain ⟨m, hm, hpk, hek, hcase⟩ := upg_facts hu
  have hmc := anc0_of_par M 1 m c hm
  have hml := par_lt M 1 c m hm
  have hmi : Anc0 M m i := anc0_par hmc (by omega) hpc
  have hmi' : m < i := by
    have := hmi.le
    have he := par1_entry_lt hm
    by_contra hn'; have hmie : m = i := by omega
    rw [hmie] at he; omega
  have hkc : Anc0 M k c ∧ k < c := by
    rcases hcase with he | hA
    · subst k
      rw [hnext] at hpk
      have heq := Option.some.inj hpk
      omega
    · exact hA
  have hki : Anc0 M k i := by
    rcases anc0_total hkc.1 hAc with h | h
    · exact h
    · by_cases hik : i = k
      · rw [hik]; exact Anc0.refl _
      · have := (anc0_par h hik hpk).le
        omega
  have hki' : k < i := by
    have := hki.le
    by_contra hn'
    have heq : k = i := by omega
    have := upg_target_e2 hu
    rw [heq] at this; omega
  have hp1i : par M 1 i = some m := by
    rw [par1_some_iff]
    refine ⟨mem_ancL_of_anc hmi (by omega), ?_, ?_⟩
    · have := par1_entry_lt hm; omega
    · intro w hw hmw
      have hwi := anc0_of_mem_ancL hw
      have hbet := par1_between hm w (hwi.trans hAc) hmw
      omega
  obtain ⟨m', hm', hp1k, hcol, _⟩ := upg_spec hu
  rw [hm] at hm'; cases hm'
  have hnexti := child_succ hAc (by omega)
  have h0next := hR0 (i + 1) i hnexti
  have h0ki := anc0_e0_lt hki (by omega)
  have hi1 : entry M 1 i ≠ 0 := by have := (upg_e12 hu).1; omega
  refine ⟨hki, hki', ?_⟩
  apply upg_of_anc_target (by omega) hi1 he2i hp1i hp1k
  · simpa only [he1] using hcol
  · exact hki
  · omega
  · have := hR0 k m hpk; omega

/-- The surviving first-child case B has a common proper ancestor upgrade. -/
theorem keep_first_zero_shared_target {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hJ : RowJ M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk) (hF : FC3 M ρ)
    {i c : Nat} {R : List Nat} {y : T} (hi : i < M.length) (hCL : CL M i = c :: R)
    (ho : ρ.o c = psi (ρ.v i) y z) (hy : y ≠ z)
    (hlo : (split y (psi (succ (ρ.v i)) z z)).2 = z) (hi2 : entry M 2 i = 0) :
    ∃ k, upg M c = some k ∧ upg M i = some k ∧ Anc0 M k i ∧ k < i := by
  have hcCL : c ∈ CL M i := by rw [hCL]; simp
  have hc := cl_mem_children hcCL
  have he1 := keep_first_row_eq hX hJ hC hG hR hF hi hCL ho hy hlo
  obtain ⟨k, hu⟩ := keep_first_upg hX hJ hC hG hR hF hi hCL ho hy hlo
  obtain ⟨hn, hnext⟩ := keep_next_child hC hG hc ho hy
  obtain ⟨hki, hkl, hui⟩ := same_zero_parent_upg hX.r0p hc he1 hi2 hnext hn hu
  exact ⟨k, hu, hui, hki, hkl⟩


/-- Case A forces a successor tail; its zero-value alternative is impossible. -/
theorem keep_lower_last_one {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hJ : RowJ M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {i c : Nat} {y : T} (hc : c ∈ children M i) (hcnt : Counted M i c)
    (ho : ρ.o c = psi (ρ.v i) y z) (hy : y ≠ z) (hrow : entry M 1 c < entry M 1 i) :
    last (ρ.v i) = one := by
  rcases keep_lower_value_shape hX hJ hC hG hR hc hcnt ho hy hrow with hz | hl
  · have hiM : i < M.length := by have := mem_children hc; omega
    exact False.elim (v_ne_z_of_e1 hC hiM (by omega) hz)
  · exact hl

/-- A row-2-one column has a non-successor final summand. -/
theorem bump_v_last_ne_one {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i : Nat} (hi : i < M.length) (hi1 : entry M 1 i ≠ 0) (hi2 : entry M 2 i = 1) :
    last (ρ.v i) ≠ one := by
  have hv := (hC i hi).2
  unfold vRhs at hv
  rw [if_neg hi1, if_neg (by omega)] at hv
  have hmot := vOpt_ot hG hi
  have hbot := isOT_bumpOmega hC hG i
  rw [sf_ot (isOT_add hmot hbot)] at hv
  rw [hv]
  obtain ⟨s, y, hshape⟩ := omega_single (sumN (one :: (children M i).map (bumpTerm M ρ i)))
  rw [hshape, last_add_single]
  rw [← hshape]
  exact bumpOmega_ne_one hC hG i

/-- Case A is excluded for every row-2-one parent, without a first-child hypothesis. -/
theorem keep_parent_one_row_eq {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hJ : RowJ M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {i c : Nat} {y : T} (hc : c ∈ children M i) (hcnt : Counted M i c)
    (ho : ρ.o c = psi (ρ.v i) y z) (hy : y ≠ z) (hi2 : entry M 2 i = 1) :
    entry M 1 c = entry M 1 i := by
  have hle := keep_row_le hC hG hR hc ho
  by_contra hne
  have hl := keep_lower_last_one hX hJ hC hG hR hc hcnt ho hy (by omega)
  have hiM : i < M.length := by have := mem_children hc; omega
  have hi1 : entry M 1 i ≠ 0 := by intro he; have := hX.toSInv.r12 i he; omega
  exact bump_v_last_ne_one hC hG hiM hi1 hi2 hl

/-- All remaining KeepShapeR work is at row-2-zero parents. -/
theorem keep_parent_one_upg {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hJ : RowJ M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {i c : Nat} {y : T} (hc : c ∈ children M i) (hcnt : Counted M i c)
    (ho : ρ.o c = psi (ρ.v i) y z) (hy : y ≠ z) (hi2 : entry M 2 i = 1) :
    upg M c = some i := by
  have he1 := keep_parent_one_row_eq hX hJ hC hG hR hc hcnt ho hy hi2
  have hc2 := keep_child_row2 hX hJ hC hG hR hc hcnt ho
  obtain ⟨hn, hnext⟩ := keep_next_child hC hG hc ho hy
  have h0c := hX.r0p c i (mem_children_iff.mp hc).2
  have h0next := hX.r0p (c + 1) c hnext
  exact upg_of_shape hX hJ hc he1 hi2 hc2 hn (by omega)


/-- R1S supplies the intermediate row omitted by the no-upgrade value comparison. -/
theorem lower_no_upg_v_lt {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {i c : Nat} (hc : c ∈ children M i) (hrow : entry M 1 c < entry M 1 i)
    (hc2 : entry M 2 c = 0) (hu : upg M c = none) : ρ.v c < ρ.v i := by
  have hcM := (mem_children hc).2
  have hic := (mem_children hc).1
  have hiM : i < M.length := by omega
  have hpc := (mem_children_iff.mp hc).2
  by_cases hc1 : entry M 1 c = 0
  · rw [v_z_of_e1 hC hcM hc1]
    exact lt_of_le_of_ne (z_le _) (Ne.symm (v_ne_z_of_e1 hC hiM (by omega)))
  obtain ⟨m, hm⟩ := par1_exists hX.e00 hX.r01 (show 0 < entry M 1 c by omega)
  obtain ⟨p, hp⟩ := par1_exists hX.e00 hX.r01 (show 0 < entry M 1 i by omega)
  have hmc := anc0_of_par M 1 m c hm
  have hml := par_lt M 1 c m hm
  have hmne : m ≠ c := by omega
  have hmi := anc0_par hmc hmne hpc
  have hpi := anc0_of_par M 1 p i hp
  have hpl := par_lt M 1 i p hp
  have hpM : p < M.length := by omega
  have h1p : entry M 1 i = entry M 1 p + 1 := by
    have hlt := par1_entry_lt hp
    obtain ⟨d, hdp, hdi⟩ := anc0_child hpi (by omega)
    have hlo := par1_between hp d hdi (par_lt M 0 d p hdp)
    have hhi := hX.r1s d p hdp
    omega
  have h1m := par1_entry_lt hm
  have hmp : Anc0 M m p := by
    rcases anc0_total hmi hpi with h | h
    · exact h
    · by_cases hpm : p = m
      · rw [hpm]; exact Anc0.refl _
      · have hbet := par1_between hp m hmi (by have := h.le; omega)
        omega
  have hmpl : m < p := by
    have := hmp.le
    by_contra hn
    have he : m = p := by omega
    rw [he] at h1m
    omega
  have hfind : (ancL M p).find? (fun q => decide (entry M 1 q < entry M 1 c)) = some m := by
    rw [find?_dec (ancL_pairwise M p)]
    refine ⟨mem_ancL_of_anc hmp (by omega), ?_, ?_⟩
    · simpa using h1m
    · intro w hw hmw
      have hwp := anc0_of_mem_ancL hw
      have hwc := hwp.trans (hpi.trans (anc0_of_child hc))
      have hbet := par1_between hm w hwc hmw
      simp only [decide_eq_false_iff_not]
      omega
  have hvmp := v_find_lt hC hG hR p hpM (entry M 1 c) m (by omega) hfind
  have hvpi := v_par1_lt hC hG hR (rk false i) i p le_rfl hiM (by omega) hp
  have hv := (hC c hcM).2
  unfold vRhs at hv
  rw [if_neg hc1, if_pos hc2, hm, hu] at hv
  have hmot := hG.ot_v m (by have := par_lt M 1 c m hm; omega)
  change ρ.v c = sf (add (ρ.v m) one) at hv
  rw [sf_ot (isOT_add hmot isOT_one), add_one_eq_succ hmot] at hv
  rw [hv]
  exact lt_of_le_of_lt (succ_le_of_lt hvmp) hvpi

/-- Case A is impossible: equal v-values at a counted nonleaf child force equal row 1. -/
theorem keep_row_eq {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hJ : RowJ M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {i c : Nat} {y : T} (hc : c ∈ children M i) (hcnt : Counted M i c)
    (ho : ρ.o c = psi (ρ.v i) y z) (hy : y ≠ z) : entry M 1 c = entry M 1 i := by
  have hle := keep_row_le hC hG hR hc ho
  by_contra hne
  have hrow : entry M 1 c < entry M 1 i := by omega
  have hc2 := keep_child_row2 hX hJ hC hG hR hc hcnt ho
  have hu := keep_lower_upg_none hX hJ hC hG hR hc ho hy hrow
  have hlt := lower_no_upg_v_lt hX hC hG hR hc hrow hc2 hu
  rw [keep_v_eq hC hG (mem_children hc).2 ho] at hlt
  exact lt_irrefl _ hlt

end Ytosk.AT1


#print axioms Ytosk.AT1.keep_v_eq
#print axioms Ytosk.AT1.keep_row_le
#print axioms Ytosk.AT1.keep_child_row2
#print axioms Ytosk.AT1.keep_next_child
#print axioms Ytosk.AT1.lower_upg_v_lt
#print axioms Ytosk.AT1.keep_lower_upg_none
#print axioms Ytosk.AT1.keep_first_limit
#print axioms Ytosk.AT1.keep_first_upg
#print axioms Ytosk.AT1.keep_first_row_eq
#print axioms Ytosk.AT1.keep_lower_value_shape
#print axioms Ytosk.AT1.same_zero_parent_upg
#print axioms Ytosk.AT1.keep_first_zero_shared_target

#print axioms Ytosk.AT1.keep_lower_last_one
#print axioms Ytosk.AT1.bump_v_last_ne_one
#print axioms Ytosk.AT1.keep_parent_one_row_eq
#print axioms Ytosk.AT1.keep_parent_one_upg

#print axioms Ytosk.AT1.lower_no_upg_v_lt
#print axioms Ytosk.AT1.keep_row_eq
