import Ytosk.V3AQSC2KidsF1

namespace Ytosk.AQS
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X

/-! ## Structure -/

/-- Ancestors of one column are linearly ordered. -/
theorem anc0_linear {M : Mat} {a b d : Nat} (ha : Anc0 M a d) (hb : Anc0 M b d) (hab : a ≤ b) : Anc0 M a b :=
  anc_between ha b hab hb.le

/-- The target of an upgrade from the column before it is a child of `P_1` of that column. -/
theorem upg_next_par0 {M : Mat} (hR0 : R0P M) {i : Nat} (hu : upg M i = some (i + 1)) :
    ∃ m, par M 1 i = some m ∧ par M 0 (i + 1) = some m := by
  obtain ⟨m, hmi, hm, hcol, _⟩ := upg_spec hu
  refine ⟨m, hmi, ?_⟩
  have he0 : entry M 0 (i + 1) = entry M 0 m + 1 := by
    have : entry M 0 (i + 1) = (col M (i + 1)).1 := rfl
    rw [this, hcol]
  have hmc := par_lt M 1 (i + 1) m hm
  have hA : Anc0 M m (i + 1) := anc0_of_par M 1 m (i + 1) hm
  obtain ⟨p, hp⟩ := par0_of_anc hA (by omega)
  have hAp : Anc0 M m p := anc0_par hA (by omega) hp
  have he0p := hR0 (i + 1) p hp
  have hmp : m = p := by
    by_contra hne
    have := anc0_e0_lt hAp hne
    omega
  rw [hmp]; exact hp

/-- A column that upgrades to the next column is not an ancestor of it. -/
theorem not_anc_upg_next {M : Mat} (hR0 : R0P M) {i : Nat} (hu : upg M i = some (i + 1)) :
    ¬ Anc0 M i (i + 1) := by
  intro hA
  obtain ⟨m, hmi, hm⟩ := upg_next_par0 hR0 hu
  have h1 := par_lt M 1 i m hmi
  have := (anc0_par hA (by omega) hm).le
  omega

/-- The column after the subtree of a child `c` of `p`, if it is still below `p`, is the next child of `p`. -/
theorem next_sibling_par0 {M : Mat} {p c t : Nat} (hc : par M 0 c = some p) (ht : 1 ≤ t)
    (hAc : Anc0 M c (t - 1)) (hnA : ¬ Anc0 M c t) (hAp : Anc0 M p t) : par M 0 t = some p := by
  have hpc := par_lt M 0 c p hc
  have hct := hAc.le
  obtain ⟨m, hm⟩ := par0_of_anc hAp (by omega)
  have hmt := par_lt M 0 t m hm
  have hApm : Anc0 M p m := anc0_par hAp (by omega) hm
  have hAmt : Anc0 M m t := Anc0.step hm (Anc0.refl m)
  have hAm1 : Anc0 M m (t - 1) := anc_between hAmt (t - 1) (by omega) (by omega)
  have hmc : m < c := by
    by_contra hge
    have hAcm : Anc0 M c m := anc0_linear hAc hAm1 (by omega)
    exact hnA (Anc0.step hm hAcm)
  have hAmc : Anc0 M m c := anc0_linear hAm1 hAc (by omega)
  have hAmp : Anc0 M m p := anc0_par hAmc (by omega) hc
  have : m = p := by have := hAmp.le; have := hApm.le; omega
  rw [← this]; exact hm

/-- A later sibling of `c` starts after the subtree of `c`. -/
theorem later_sibling_ge {M : Mat} {p c c' t : Nat} (hc : par M 0 c = some p) (hc' : par M 0 c' = some p)
    (hcc : c < c') (hAc : Anc0 M c (t - 1)) : t ≤ c' := by
  by_contra hlt
  have hpc := par_lt M 0 c p hc
  have hA : Anc0 M c c' := anc_between hAc c' (by omega) (by omega)
  have := (anc0_par hA (by omega) hc').le
  omega

/-- No column of the subtree of `p` is at or after the first column outside it. -/
theorem desc_lt_end {M : Mat} {p t c' : Nat} (hAp : Anc0 M p (t - 1)) (hnA : ¬ Anc0 M p t) (ht : 1 ≤ t)
    (hA : Anc0 M p c') : c' < t := by
  by_contra hge
  exact hnA (anc_between hA t (by have := hAp.le; omega) (by omega))

/-- Siblings do not increase (not only consecutive ones). -/
theorem sib_colLe {N : Mat} (hSD : SibDec N) {p c d : Nat}
    (hc : c ∈ children N p) (hd : d ∈ children N p) (hcd : c ≤ d) : colLe (col N d) (col N c) := by
  rcases Nat.eq_or_lt_of_le hcd with rfl | hcd
  · unfold colLe; exact Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩
  obtain ⟨A, B, he⟩ := List.append_of_mem hc
  have hdB : d ∈ B := by
    rw [he] at hd
    rcases List.mem_append.mp hd with hd | hd
    · have hs := children_sorted N p
      rw [he] at hs
      have := (List.pairwise_append.mp hs).2.2 d hd c (by simp)
      omega
    · rcases List.mem_cons.mp hd with hd | hd
      · omega
      · exact hd
  exact sib_le hSD B A c he d hdB

/-- If the last child of `p` is its bump child, every child of `p` is a bump child. -/
theorem all_bump_of_last {M : Mat} (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hBE : BumpE2 M)
    {p j : Nat} (hj : j ∈ children M p) (hjb : col M j = bump M p) (hlast : ∀ c ∈ children M p, c ≤ j) :
    ∀ c ∈ children M p, col M c = bump M p := by
  intro c hc
  have hp2 : entry M 2 p = 1 := hBE p j hj hjb
  have hle : colLe (bump M p) (col M c) := by rw [← hjb]; exact sib_colLe hSD hc hj (hlast c hc)
  have h0 := hR0 c p (mem_children_iff.mp hc).2
  have h1 := hZ1 p c hp2 hc
  have h2 := hZ2 c
  rw [entry_col] at hle ⊢
  unfold colLe at hle
  unfold bump at hle ⊢
  simp only [Prod.mk.injEq] at hle ⊢
  omega

/-- A column all of whose children are bump children has no counted child. -/
theorem cl_nil_of_all_bump {M : Mat} {p : Nat} (h : ∀ c ∈ children M p, col M c = bump M p) : CL M p = [] := by
  unfold CL
  rw [List.filter_eq_nil_iff]
  intro c hc
  simp only [decide_eq_true_eq]
  intro hcnt
  exact hcnt.1 (h c hc)

/-- The last element of the sorted list of children. -/
theorem getLast_children {M : Mat} {p j : Nat} (h : (children M p).getLast? = some j) :
    j ∈ children M p ∧ ∀ c ∈ children M p, c ≤ j := by
  have hmem : j ∈ children M p := List.mem_of_getLast? h
  obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.mp h
  have hsorted := children_sorted M p
  rw [hA] at hsorted
  refine ⟨hmem, ?_⟩
  intro c hc
  rw [hA] at hc
  rcases List.mem_append.mp hc with hcA | hcs
  · exact le_of_lt ((List.pairwise_append.mp hsorted).2.2 c hcA j (by simp))
  · simp at hcs; omega

end Ytosk.AQS
