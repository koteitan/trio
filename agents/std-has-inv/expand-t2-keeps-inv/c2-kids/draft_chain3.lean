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

/-- A topped column has no counted child. -/
theorem cl_nil_of_topped {M : Mat} (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hBE : BumpE2 M)
    {p : Nat} (ht : topped M p = true) : CL M p = [] := by
  unfold topped at ht
  cases hl : (children M p).getLast? with
  | none =>
    have hnil : children M p = [] := List.getLast?_eq_none_iff.mp hl
    unfold CL; rw [hnil]; rfl
  | some j =>
    rw [hl] at ht
    obtain ⟨hj, hlast⟩ := getLast_children hl
    exact cl_nil_of_all_bump (all_bump_of_last hR0 hZ2 hSD hZ1 hBE hj (by simpa using ht) hlast)

/-- A topped column with a child has row 2 equal to `1`. -/
theorem e2_of_topped_child {M : Mat} (hBE : BumpE2 M) {m c : Nat} (hc : c ∈ children M m)
    (ht : topped M m = true) : entry M 2 m = 1 := by
  unfold topped at ht
  cases hl : (children M m).getLast? with
  | none =>
    have hnil : children M m = [] := List.getLast?_eq_none_iff.mp hl
    rw [hnil] at hc; simp at hc
  | some j =>
    rw [hl] at ht
    exact hBE m j (List.mem_of_getLast? hl) (by simpa using ht)

/-! ## Values -/

/-- **One step of `sp` is monotone in the last summand**, whether or not the trigger switches: the new summand
is at most the old one, and if its argument is not `0` it has the old subscript and a smaller argument. -/
theorem step_mono {a B' s y s' y' : T} (hot' : isOT (psi s' y' z) = true) (hot : isOT (psi s y z) = true)
    (hle : psi s' y' z ≤ psi s y z) (hss : y' ≠ z → s' = s ∧ y' ≤ y) :
    step a B' s' y' z ≤ step a B' s y z := by
  by_cases htT : lt B' y' = true ∧ lt (psi a z z) (psi s' y' z) = true
  · have hy' : y' ≠ z := by
      intro h0; rw [h0] at htT; exact T.not_lt_z _ htT.1
    obtain ⟨hs, hyy⟩ := hss hy'
    subst hs
    rcases (le_iff _ _).mp hyy with hlt | heq
    · have htM := trig_mono hlt htT.1 htT.2
      unfold step
      rw [if_pos htT, if_pos htM]
      exact H_mono hot' hot hyy
    · rw [heq]
  · unfold step
    rw [if_neg htT]
    by_cases htM : lt B' y = true ∧ lt (psi a z z) (psi s y z) = true
    · rw [if_pos htM]
      exact le_trans (add_le_add_left _ hle) (add_le_H hot htM.1)
    · rw [if_neg htM]
      exact add_le_add_left _ hle

/-- The relation carried along the chain at an `o`-call: the value does not grow, and a nonzero argument keeps
its subscript and does not grow. -/
def ORel (σ ρ : Valn) (i : Nat) : Prop :=
  σ.o i ≤ ρ.o i ∧ ∀ s y, σ.o i = psi s y z → y ≠ z → ∃ yM, ρ.o i = psi s yM z ∧ y ≤ yM

/-- **The frame of a column whose last counted child is the only changed one.** -/
theorem frame_last_mono {M N : Mat} {ρ σ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ) (hCN : Cons N σ)
    (hGN : Good3 N σ) {p : Nat} (hpM : p < M.length) (hpN : p < N.length) (hcl : CL N p = CL M p)
    (hv : σ.v p = ρ.v p) {Le : List Nat} {c : Nat} (hCL : CL M p = Le ++ [c])
    (hLe : ∀ d ∈ Le, σ.o d = ρ.o d) (hc : ORel σ ρ c) : ORel σ ρ p := by
  have hoM := o_cl_eq hC hG hpM
  have hoN := o_cl_eq hCN hGN hpN
  obtain ⟨hsM, hpM'⟩ := cl_vals hC hG hpM
  obtain ⟨hsN, hpN'⟩ := cl_vals hCN hGN hpN
  rw [hcl, hv] at hoN
  rw [hcl] at hsN hpN'
  rw [hCL] at hoM hoN hsM hpM' hsN hpN'
  simp only [List.map_append, List.map_singleton] at hoM hoN hsM hpM' hsN hpN'
  obtain ⟨s', y', hsy'⟩ := (hsN (σ.o c) (by simp)).2
  obtain ⟨s, y, hsy⟩ := (hsM (ρ.o c) (by simp)).2
  have hmap : Le.map σ.o = Le.map ρ.o := List.map_congr_left hLe
  have hsN' : ∀ t ∈ Le.map σ.o ++ [psi s' y' z], Single t := by rw [← hsy']; exact hsN
  have hpN'' : (Le.map σ.o ++ [psi s' y' z]).Pairwise (fun a b => b ≤ a) := by rw [← hsy']; exact hpN'
  have hsM' : ∀ t ∈ Le.map ρ.o ++ [psi s y z], Single t := by rw [← hsy]; exact hsM
  have hpM'' : (Le.map ρ.o ++ [psi s y z]).Pairwise (fun a b => b ≤ a) := by rw [← hsy]; exact hpM'
  have hXe : spArg (ρ.v p) z (sumN (Le.map σ.o ++ [σ.o c])) =
      step (ρ.v p) (spArg (ρ.v p) z (sumN (Le.map ρ.o))) s' y' z := by
    rw [hsy', spArg_snoc hsN' hpN'', hmap]
  have hBe : spArg (ρ.v p) z (sumN (Le.map ρ.o ++ [ρ.o c])) =
      step (ρ.v p) (spArg (ρ.v p) z (sumN (Le.map ρ.o))) s y z := by
    rw [hsy, spArg_snoc hsM' hpM'']
  have hocN : isOT (psi s' y' z) = true := (hsN' _ (by simp)).1
  have hocM : isOT (psi s y z) = true := (hsM' _ (by simp)).1
  have hle : psi s' y' z ≤ psi s y z := by rw [← hsy', ← hsy]; exact hc.1
  have hss : y' ≠ z → s' = s ∧ y' ≤ y := by
    intro hy'
    obtain ⟨yM, hyM, hyy⟩ := hc.2 s' y' hsy' hy'
    rw [hsy] at hyM
    simp only [psi.injEq] at hyM
    exact ⟨hyM.1.symm, by rw [hyM.2.1]; exact hyy⟩
  have hXB := step_mono (a := ρ.v p) (B' := spArg (ρ.v p) z (sumN (Le.map ρ.o))) hocN hocM hle hss
  rw [← hXe, ← hBe] at hXB
  unfold ORel
  rw [hoM, hoN]
  refine ⟨?_, ?_⟩
  · rcases (le_iff _ _).mp hXB with h | h
    · exact psi_le_psi_of (Or.inr ⟨rfl, Or.inl h⟩)
    · rw [h]
  · intro s0 y0 he _
    simp only [psi.injEq] at he
    exact ⟨_, by rw [← he.1], by rw [← he.2.1]; exact hXB⟩

/-- **A column without counted children** on both sides, with a smaller `v`. -/
theorem oRel_of_no_cl {M N : Mat} {ρ σ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ) (hCN : Cons N σ)
    (hGN : Good3 N σ) {p : Nat} (hpM : p < M.length) (hpN : p < N.length) (hclM : CL M p = [])
    (hclN : CL N p = []) (hv : σ.v p ≤ ρ.v p) : ORel σ ρ p := by
  have hoM := o_of_no_counted hC hpM (hG.ot_v p hpM) (no_cnt_of_cl_nil hclM)
  have hoN := o_of_no_counted hCN hpN (hGN.ot_v p hpN) (no_cnt_of_cl_nil hclN)
  unfold ORel
  rw [hoM, hoN]
  refine ⟨?_, ?_⟩
  · rcases (le_iff _ _).mp hv with h | h
    · exact psi_le_psi_of (Or.inl h)
    · rw [h]
  · intro s y he hy
    simp only [psi.injEq] at he
    exact absurd he.2.1.symm hy

theorem isOT_bumpTerm_of {M : Mat} {τ : Valn} (h : ∀ d, d < M.length → isOT (τ.o d) = true) (i j : Nat) :
    isOT (bumpTerm M τ i j) = true := by
  unfold bumpTerm
  split
  · apply isOT_omega; apply isOT_sumN
    intro t ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    exact h d (mem_children hd).2
  · rfl

/-- **A column and its upgrade target have the same `v`**, for a valuation that satisfies the `v`-equations of
`M` at both. -/
theorem v_upg_eq_of_eqs {M : Mat} {τ : Valn} (hZ2 : Z2 M) {i k : Nat} (hu : upg M i = some k)
    (hvi : τ.v i = vRhs M τ i) (hvk : τ.v k = vRhs M τ k)
    (hotm : ∀ m, par M 1 i = some m → isOT (τ.v m) = true)
    (hotb : ∀ j, isOT (bumpTerm M τ k j) = true) : τ.v i = τ.v k := by
  obtain ⟨m, hmi, hmk, hcol, _⟩ := upg_spec hu
  have hn : ¬ (entry M 1 i = 0 ∨ entry M 2 i = 1 ∨ i + 1 = M.length) := by
    intro h; unfold upg at hu; rw [if_pos h] at hu; cases hu
  have he1i : entry M 1 i ≠ 0 := fun h => hn (Or.inl h)
  have he2i : entry M 2 i = 0 := by
    have := hZ2 i
    have : entry M 2 i ≠ 1 := fun h => hn (Or.inr (Or.inl h))
    omega
  have he1k : entry M 1 k = entry M 1 i := e1_of_col hcol
  have he2k : entry M 2 k = entry M 2 m + 1 := e2_of_col hcol
  set Y := sumN (one :: (children M k).map (bumpTerm M τ k)) with hY
  have hk' : τ.v k = sf (add (τ.v m) (omega Y)) := by
    rw [hvk]; unfold vRhs
    rw [if_neg (by omega), if_neg (by omega), hmk]; rfl
  have hi' : τ.v i = sf (add (τ.v m) (last (τ.v k))) := by
    rw [hvi]; unfold vRhs
    rw [if_neg he1i, if_pos he2i, hmi, hu]; rfl
  obtain ⟨s0, y0, hw0⟩ := omega_psi_form Y
  have hYot : isOT Y = true := by
    apply isOT_sumN
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
      exact hotb d
  have hW : isOT (add (τ.v m) (omega Y)) = true := isOT_add (hotm m hmi) (isOT_omega hYot)
  rw [sf_ot hW] at hk'
  rw [hi', hk', hw0, last_add_single, ← hw0, sf_ot hW]

/-- **The `v` of a column whose last child is its bump child** is monotone in the `o` of the last child of that
bump child, for two valuations that satisfy the `v`-equation of `M` at the column. -/
theorem v_bump_mono_of_eqs {M : Mat} {ρ σ : Valn} {i j k : Nat} {Lb Kb : List Nat}
    (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0)
    (hvρ : ρ.v i = vRhs M ρ i) (hvσ : σ.v i = vRhs M σ i)
    (hpar : vOpt σ (par M 1 i) = vOpt ρ (par M 1 i)) (hA : isOT (vOpt ρ (par M 1 i)) = true)
    (hch : children M i = Lb ++ [j]) (hjb : col M j = bump M i)
    (hLb : ∀ d ∈ Lb, bumpTerm M σ i d = bumpTerm M ρ i d)
    (hLbot : ∀ d ∈ Lb, isOT (bumpTerm M ρ i d) = true)
    (hkids : children M j = Kb ++ [k]) (hKb : ∀ d ∈ Kb, σ.o d = ρ.o d)
    (hKbot : ∀ d ∈ Kb, isOT (ρ.o d) = true)
    (hkσ : isOT (σ.o k) = true) (hkρ : isOT (ρ.o k) = true) (hle : σ.o k ≤ ρ.o k) :
    σ.v i ≤ ρ.v i := by
  have hform : ∀ τ : Valn, vRhs M τ i = sf (add (vOpt τ (par M 1 i))
      (omega (sumN ((one :: Lb.map (bumpTerm M τ i)) ++ [omega (sumN (Kb.map τ.o ++ [τ.o k]))])))) := by
    intro τ
    unfold vRhs
    rw [if_neg h1, if_neg h2, hch, List.map_append, List.map_singleton]
    have : bumpTerm M τ i j = omega (sumN (Kb.map τ.o ++ [τ.o k])) := by
      unfold bumpTerm
      rw [if_pos hjb, hkids, List.map_append, List.map_singleton]
    rw [this]; rfl
  rw [hvρ, hvσ, hform ρ, hform σ, hpar]
  have hmapL : Lb.map (bumpTerm M σ i) = Lb.map (bumpTerm M ρ i) := List.map_congr_left hLb
  have hmapK : Kb.map σ.o = Kb.map ρ.o := List.map_congr_left hKb
  rw [hmapL, hmapK]
  set P := one :: Lb.map (bumpTerm M ρ i) with hP
  set SK := sumN (Kb.map ρ.o) with hSK
  have hPot : isOT (sumN P) = true := by
    apply isOT_sumN
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
      exact hLbot d hd
  have hSKot : isOT SK = true := by
    apply isOT_sumN
    intro t ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    exact hKbot d hd
  have hgσ : isOT (add SK (σ.o k)) = true := isOT_add hSKot hkσ
  have hgρ : isOT (add SK (ρ.o k)) = true := isOT_add hSKot hkρ
  rw [sumN_snoc, sumN_snoc, sumN_snoc, sumN_snoc, sf_ot hgσ, sf_ot hgρ]
  have hw : omega (add SK (σ.o k)) ≤ omega (add SK (ρ.o k)) :=
    omega_le_omega hgσ hgρ (add_le_add_left _ hle)
  have hxσ : isOT (add (sumN P) (omega (add SK (σ.o k)))) = true := isOT_add hPot (isOT_omega hgσ)
  have hxρ : isOT (add (sumN P) (omega (add SK (ρ.o k)))) = true := isOT_add hPot (isOT_omega hgρ)
  rw [sf_ot hxσ, sf_ot hxρ]
  have hX : omega (add (sumN P) (omega (add SK (σ.o k)))) ≤ omega (add (sumN P) (omega (add SK (ρ.o k)))) :=
    omega_le_omega hxσ hxρ (add_le_add_left _ hw)
  have hfσ : isOT (add (vOpt ρ (par M 1 i)) (omega (add (sumN P) (omega (add SK (σ.o k)))))) = true :=
    isOT_add hA (isOT_omega hxσ)
  have hfρ : isOT (add (vOpt ρ (par M 1 i)) (omega (add (sumN P) (omega (add SK (ρ.o k)))))) = true :=
    isOT_add hA (isOT_omega hxρ)
  rw [sf_ot hfσ, sf_ot hfρ]
  exact add_le_add_left _ hX

/-! ## The equations of `N = M[n]` before `x` -/

/-- **The `v`-equation of `N = M[n]` at a column `i < x − 1`, `i ≠ q`, is the `v`-equation of `M`.** -/
theorem vRhs_N_eq {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
    {n : Nat} (hn : 2 ≤ n) (σ : Valn) {i : Nat} (hi : i + 1 < r + L) (hiq : i ≠ q) :
    vRhs (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ i =
      vRhs M σ i := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hrx0 : r < r + L := par_lt M 2 _ _ hr
  have hA0 : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have hrq0 : Anc0 M r q := anc0_par hA0 (by have := par_lt M 0 _ _ hq; omega) hq
  have hrq : r < q := by have := hrq0.le; omega
  obtain ⟨qp, rfl⟩ : ∃ qp, q = r + qp := ⟨q - r, by omega⟩
  set d0 := entry M 0 (r + L) - entry M 0 r with hd0def
  set d1 := entry M 1 (r + L) - entry M 1 r with hd1def
  set N := TRIO.gexp M r L d0 d1 n with hN
  have hqx : r + qp < r + L := par_lt M 0 _ _ hq
  have hqp : qp < L := by omega
  have hL0 : 0 < L := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have he0lt := anc0_e0_lt hA (by omega)
  have hd0e : entry M 0 (r + L) = entry M 0 r + d0 := by omega
  have hm1 : 1 ≤ n := by omega
  have hT : N.take (r + L) = M.take (r + L) := gexp_take_x hlen (by omega)
  have hcolN : ∀ i, i < r + L → col N i = col M i := fun i hi => col_gexp_pre hlen hm1 hi
  have hbN : ∀ c, c < r + L → bump N c = bump M c := fun c hc => by
    unfold bump; rw [entry_gexp_pre hlen hm1 0 hc, entry_gexp_pre hlen hm1 1 hc]
  have hchN : ∀ i, i < r + L → children N i = children M i :=
    fun i hi => children_N2Q hlen hL0 hA hq hqp hd0e (by omega) hn hi
  have hxc : ∀ i c, c ∈ children M i → r + L ≤ c → c = r + L ∧ i = r + qp := by
    intro i c hc hcx
    have := (mem_children hc).2
    have hcx' : c = r + L := by omega
    refine ⟨hcx', ?_⟩
    have h' := (mem_children_iff.mp hc).2; rw [hcx', hq] at h'; exact (Option.some.inj h').symm
  have hix' : i < r + L := by omega
  unfold vRhs
  rw [entry_gexp_pre hlen hm1 1 hix', entry_gexp_pre hlen hm1 2 hix']
  have hpar : par N 1 i = par M 1 i := by rw [← par_take N 1 i hix', hT, par_take M 1 i hix']
  rw [hpar]
  by_cases h1 : entry M 1 i = 0
  · simp only [h1, if_true]
  rw [if_neg h1, if_neg h1]
  by_cases h2' : entry M 2 i = 0
  · rw [if_pos h2', if_pos h2']
    have hupg : upg N i = upg M i := by rw [← upg_take _ hi, hT, upg_take M hi]
    rw [hupg]
  · rw [if_neg h2', if_neg h2', hchN i hix']
    have hbt : (children M i).map (bumpTerm N σ i) = (children M i).map (bumpTerm M σ i) := by
      apply List.map_congr_left
      intro j hj
      have hjx : j < r + L := by
        by_contra h'
        exact hiq (hxc i j hj (by omega)).2
      unfold bumpTerm
      rw [hcolN j hjx, hbN i hix']
      by_cases hjb : col M j = bump M i
      · rw [if_pos hjb, if_pos hjb, hchN j hjx]
      · rw [if_neg hjb, if_neg hjb]
    rw [hbt]

end Ytosk.AQS
