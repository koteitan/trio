/-
**C2Kids6 holds: the chain engine of the case C2 (agent QS, 2026-11-15).**

Field 2 of `T2C2Kids6`: in the case C2 the last counted child `c₀` of `r` satisfies
`o_N(c₀) = ψ_s(y)`, `y ≠ 0`  ⟹  `o_M(c₀) = ψ_s(y_M)`, `y ≤ y_M`     (`N = M[n]`).

Between `M` and `N` the values before `q` change only through `v(q − 1)`, which reads `v(q)` by an upgrade
(`C2_vw_le`: `v_N(q − 1) ≤ v_M(q − 1)`). `c2_chain` follows the closure of the changed calls by induction on the
rank and shows that it is one chain, along which nothing grows:
- a changed `v` sits at a topped column (a leaf that upgrades to the next column, or a column whose last child
  is its bump child), so its `o` has argument `0` on both sides (`oRel_of_no_cl`);
- `v(t − 1) = v(t)` for an upgrade to the next column (`v_upg_eq_of_eqs`), and the `v` of a bump-type column is
  monotone in the `o` of the last child of its last bump child (`v_bump_mono_of_eqs`);
- a changed `o` with unchanged `v` has exactly one changed counted child, the last counted one, and one step of
  `sp` is monotone in its last summand whether or not the trigger switches (`step_mono`, by `add_le_H`;
  `frame_last_mono`).
The position invariant `ChainK`: the subtree of the column of a changed call ends just before the target `t` of
an upgrade from `t − 1`, where `t = q` or `v(t)` is a changed call of smaller rank. The children of a column
after a changed child are such targets, which are topped and therefore not counted.

With field 1 (`V3AQSC2KidsF1.lean`) this proves the hypothesis `hK6` of `translation_order_res30`: `hK6_holds`.
-/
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

/-! ## The chain -/

/-- The position of a changed call: the subtree of its column ends just before the target `t` of an upgrade
from `t − 1`, and `t` is `q` or a column whose `v` is in the closure with a smaller rank. -/
def ChainK (M : Mat) (S : Bool → Nat → Prop) (rk : Bool → Nat → Nat) (q : Nat) (b : Bool) (i : Nat) : Prop :=
  ∃ t, 1 ≤ t ∧ t ≤ q ∧ upg M (t - 1) = some t ∧ Anc0 M i (t - 1) ∧ ¬ Anc0 M i t ∧
    (t = q ∨ (DepS M S false t ∧ rk false t < rk b i))

/-- The invariant of the chain at a call: a changed `v` sits at a topped column and does not grow; a changed `o`
satisfies `ORel`. -/
def ChainInv (M : Mat) (S : Bool → Nat → Prop) (rk : Bool → Nat → Nat) (ρ σ : Valn) (q r : Nat)
    (b : Bool) (i : Nat) : Prop :=
  r < i ∧ ChainK M S rk q b i ∧ (b = false → σ.v i ≤ ρ.v i ∧ topped M i = true) ∧ (b = true → ORel σ ρ i)

/-- **The chain engine of the case C2.** Every call before `q` in the closure of the changed calls, of rank below
`rk (o, r)`, satisfies the invariant: the changes run along one chain from `v(q − 1)`, and the values do not grow. -/
theorem c2_chain {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ) :
    ∀ b i, DepS M (SC2 M q r) b i → i < q → rk b i < rk true r →
      ChainInv M (SC2 M q r) rk ρ σ q r b i := by
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have he2r : entry M 2 r = 0 := (par2_facts I.z2 (show r + L < M.length by omega) hr).1
  have hsub : ∀ i, r < i → i < M.length → Anc0 M r i := fun i hri hiM =>
    anc_between (anc0_of_par M 2 r (r + L) hr) i (by omega) (by omega)
  have hag := C_dep_agree hM hS I hz h2 hlen hr hq hqr hn hCN
  have hlN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  have hNlen : M.length ≤ (G2 M r L n).length := by omega
  have hEv : ∀ i, i + 1 < r + L → i ≠ q → σ.v i = vRhs M σ i := fun i hi hiq => by
    rw [(hCN i (by omega)).2]; exact vRhs_N_eq hM hS I hz h2 hlen hr hq hqr hn σ hi hiq
  have hclN : ∀ i, i < r + L → i ≠ r → i ≠ q → CL (G2 M r L n) i = CL M i := fun i hi hir hiq =>
    C_cl_eq hM hS I hz h2 hlen hr hq hqr hn hi hir hiq
  have hσo : ∀ d, d < M.length → isOT (σ.o d) = true := fun d hd => hGN.ot_o d (by omega)
  have hdesc : ∀ p e, r < p → p < q → Anc0 M p e → e < q := by
    intro p e hrp hpq' hA
    by_contra hge
    have hAq : Anc0 M p q := anc_between hA q (by omega) (by omega)
    have := (anc0_par hAq (by omega) hpq).le
    omega
  have key : ∀ K, ∀ b i, rk b i ≤ K → DepS M (SC2 M q r) b i → i < q → rk b i < rk true r →
      ChainInv M (SC2 M q r) rk ρ σ q r b i := by
    intro K
    induction K using Nat.strongRecOn with
    | _ K ih =>
      intro b i hK hD hi hrk
      have hiM : i < M.length := by omega
      have hiN : i < (G2 M r L n).length := by omega
      obtain ⟨hRv, hRc, hRr⟩ := I.rank i hiM
      have IH : ∀ b' i', rk b' i' < rk b i → DepS M (SC2 M q r) b' i' → i' < q →
          ChainInv M (SC2 M q r) rk ρ σ q r b' i' := fun b' i' hlt hD' hi' =>
        ih (rk b' i') (by omega) b' i' (le_refl _) hD' hi' (by omega)
      -- the `v` of `P_1` of a call is not in the closure
      have hparfix : ∀ m, rk false i ≤ rk b i → par M 1 i = some m → entry M 1 i ≠ 0 →
          ¬ DepS M (SC2 M q r) false m := by
        intro m hrk' hm h1' hdm
        have hmi := par_lt M 1 i m hm
        have hrkm := (hRr h1').1 m hm
        obtain ⟨_, _, hvm, _⟩ := IH false m (by omega) hdm (by omega)
        have htop := (hvm rfl).2
        have hAm : Anc0 M m i := anc0_of_par M 1 m i hm
        obtain ⟨p, hpm, hpi⟩ := anc0_child hAm (by omega)
        have hpM : p ∈ children M m := mem_children_iff.mpr ⟨by have := hpi.le; omega, hpm⟩
        exact no_par1_of_e2 I.z1 hiM (e2_of_topped_child I.be hpM htop) hm
      cases b with
      | false =>
        cases hD with
        | seed hs =>
          rcases hs with hA | ⟨hf, _⟩
          · have := hA.le; omega
          · cases hf
        | @vpar _ m h1 hm hdm => exact absurd hdm (hparfix m (le_refl _) hm h1)
        | @vupg _ k h1 h2' hk hdk =>
          have hrkk := (hRr h1).2.1 h2' k hk
          obtain ⟨_, _, _, _, hcase⟩ := upg_spec hk
          rcases hcase with hk1 | ⟨hAk, hki⟩
          · subst hk1
            have hnA := not_anc_upg_next I.r0p hk
            have hkq : i + 1 ≤ q := by omega
            have hIHk : i + 1 < q → ChainInv M (SC2 M q r) rk ρ σ q r false (i + 1) :=
              fun h => IH false (i + 1) hrkk hdk h
            have hri : r < i := by
              have hle : r ≤ i := by
                rcases Nat.lt_or_ge (i + 1) q with h | h
                · have := (hIHk h).1; omega
                · omega
              rcases Nat.eq_or_lt_of_le hle with e | h
              · exfalso
                rw [← e] at hnA
                exact hnA (hsub (r + 1) (by omega) (by omega))
              · exact h
            have hnil : children M i = [] := by
              rw [List.eq_nil_iff_forall_not_mem]
              intro c hc
              have hic := (mem_children hc).1
              exact hnA (anc_between (anc0_of_child hc) (i + 1) (by omega) (by omega))
            have htop : topped M i = true := by unfold topped; rw [hnil]; rfl
            have hKK : ChainK M (SC2 M q r) rk q false i := by
              refine ⟨i + 1, by omega, hkq, by simpa using hk, by simpa using Anc0.refl i, hnA, ?_⟩
              rcases Nat.lt_or_ge (i + 1) q with h | h
              · exact Or.inr ⟨hdk, hrkk⟩
              · exact Or.inl (by omega)
            have hvle : σ.v i ≤ ρ.v i := by
              rcases Nat.lt_or_ge (i + 1) q with h | h
              · have hk1 := ((hIHk h).2.2.1 rfl).1
                have e1 : ρ.v i = ρ.v (i + 1) :=
                  v_upg_eq_of_eqs I.z2 hk (I.cons i hiM).2 (I.cons (i + 1) (by omega)).2
                    (fun m hm => I.good.ot_v m (by have := par_lt M 1 i m hm; omega))
                    (fun j => isOT_bumpTerm I.good (i + 1) j)
                have e2 : σ.v i = σ.v (i + 1) :=
                  v_upg_eq_of_eqs I.z2 hk (hEv i (by omega) (by omega)) (hEv (i + 1) (by omega) (by omega))
                    (fun m hm => hGN.ot_v m (by have := par_lt M 1 i m hm; omega))
                    (fun j => isOT_bumpTerm_of hσo (i + 1) j)
                rw [e1, e2]; exact hk1
              · have hq1 : i + 1 = q := by omega
                exact C2_vw_le hM hS I hz h2 hlen hr hq hqr hn hCN hq1 (by rw [← hq1]; exact hk)
            exact ⟨hri, hKK, fun _ => ⟨hvle, htop⟩, fun h => by cases h⟩
          · obtain ⟨_, _, hvk, _⟩ := IH false k hrkk hdk (by omega)
            have := I.uat i k hk (by omega)
            rw [(hvk rfl).2] at this
            cases this
        | @vbump _ j k h1 h2' hj hjb hk hdk =>
          have hrkk := (hRr h1).2.2 h2' j hj hjb k hk
          have hpk := (mem_children_iff.mp hk).2
          have hpj := (mem_children_iff.mp hj).2
          have hij := (mem_children hj).1
          have hjk := (mem_children hk).1
          have hkM := (mem_children hk).2
          have hjM := (mem_children hj).2
          have he2i : entry M 2 i = 1 := I.be i j hj hjb
          have he2j : entry M 2 j = 1 :=
            e2_of_col (show col M j = (entry M 0 i + 1, entry M 1 i, 1) from hjb)
          have hAik : Anc0 M i k := Anc0.step hpk (Anc0.step hpj (Anc0.refl i))
          have hup_r : r < k → r < i := by
            intro hrk'
            have hArk : Anc0 M r k := hsub k hrk' hkM
            have hArj : Anc0 M r j := anc0_par hArk (by omega) hpk
            have hjr : j ≠ r := by intro e; rw [e] at he2j; omega
            have hAri : Anc0 M r i := anc0_par hArj (fun e => hjr e.symm) hpj
            have hir : i ≠ r := by intro e; rw [e] at he2i; omega
            have := hAri.le; omega
          have hkq : k < q := by
            by_contra hge
            have hAq : Anc0 M i q := anc_between hAik q (by omega) (by omega)
            have hAr : Anc0 M i r := anc0_par hAq (by omega) hpq
            have := hAr.le
            have := hup_r (by omega)
            omega
          obtain ⟨hrk0, hKKk, _, hok⟩ := IH true k hrkk hdk hkq
          have hri : r < i := hup_r hrk0
          have hORk := hok rfl
          obtain ⟨t, h1t, htq, hut, hAt, hnAt, hcase⟩ := hKKk
          have htM : t - 1 < M.length := by omega
          have hnAj : ¬ Anc0 M j t := by
            intro hA
            have hp := next_sibling_par0 hpk h1t hAt hnAt hA
            exact no_next_upg_child_e2 I.r0p I.z2 (mem_children_iff.mpr ⟨by omega, hp⟩) he2j hut
          have hAjt : Anc0 M j (t - 1) := Anc0.trans (Anc0.step hpk (Anc0.refl j)) hAt
          have hnAi : ¬ Anc0 M i t := by
            intro hA
            have hp := next_sibling_par0 hpj h1t hAjt hnAj hA
            exact no_next_upg_child_e2 I.r0p I.z2 (mem_children_iff.mpr ⟨by omega, hp⟩) he2i hut
          have hAit : Anc0 M i (t - 1) := Anc0.trans (Anc0.step hpj (Anc0.refl i)) hAjt
          have hKK : ChainK M (SC2 M q r) rk q false i :=
            ⟨t, h1t, htq, hut, hAit, hnAi, hcase.imp id (fun ⟨hd, hr'⟩ => ⟨hd, by omega⟩)⟩
          have hlastj : (children M i).getLast? = some j :=
            last_child_path htM hpj hAjt (by rw [Nat.sub_add_cancel h1t]; exact hnAi)
          have hlastk : (children M j).getLast? = some k :=
            last_child_path htM hpk hAt (by rw [Nat.sub_add_cancel h1t]; exact hnAj)
          have htop : topped M i = true := by
            unfold topped; rw [hlastj]; simpa using hjb
          obtain ⟨Lb, hLb⟩ := List.getLast?_eq_some_iff.mp hlastj
          obtain ⟨Kb, hKb⟩ := List.getLast?_eq_some_iff.mp hlastk
          have hpar : vOpt σ (par M 1 i) = vOpt ρ (par M 1 i) := by
            cases hm : par M 1 i with
            | none => rfl
            | some m =>
              have hmi := par_lt M 1 i m hm
              exact (hag m (by omega)).2 (hparfix m (le_refl _) hm h1)
          have hA : isOT (vOpt ρ (par M 1 i)) = true := by
            cases hm : par M 1 i with
            | none => rfl
            | some m => exact I.good.ot_v m (by have := par_lt M 1 i m hm; omega)
          have hsortI := children_sorted M i
          rw [hLb] at hsortI
          have hsortJ := children_sorted M j
          rw [hKb] at hsortJ
          have hLbeq : ∀ d ∈ Lb, bumpTerm M σ i d = bumpTerm M ρ i d := by
            intro d hd
            have hdj : d < j := (List.pairwise_append.mp hsortI).2.2 d hd j (by simp)
            have hdch : d ∈ children M i := by rw [hLb]; exact List.mem_append_left _ hd
            have hpd := (mem_children_iff.mp hdch).2
            have hid := (mem_children hdch).1
            unfold bumpTerm
            by_cases hdb : col M d = bump M i
            · rw [if_pos hdb, if_pos hdb]
              have he2d : entry M 2 d = 1 :=
                e2_of_col (show col M d = (entry M 0 i + 1, entry M 1 i, 1) from hdb)
              have : (children M d).map σ.o = (children M d).map ρ.o := by
                apply List.map_congr_left
                intro e he
                have hpe := (mem_children_iff.mp he).2
                have heM := (mem_children he).2
                apply (hag e heM).1
                intro hde
                have hrke := (hRr h1).2.2 h2' d hdch hdb e he
                have heq' : e < q := hdesc i e hri hi (Anc0.step hpe (Anc0.step hpd (Anc0.refl i)))
                obtain ⟨_, hKKe, _, _⟩ := IH true e hrke hde heq'
                obtain ⟨te, h1te, hteq, hute, hAte, hnAte, _⟩ := hKKe
                by_cases hAd : Anc0 M d te
                · have hp := next_sibling_par0 hpe h1te hAte hnAte hAd
                  exact no_next_upg_child_e2 I.r0p I.z2 (mem_children_iff.mpr ⟨by omega, hp⟩) he2d hute
                · have hAdte : Anc0 M d (te - 1) := Anc0.trans (Anc0.step hpe (Anc0.refl d)) hAte
                  have hle := later_sibling_ge hpd hpj hdj hAdte
                  have hAi : Anc0 M i te :=
                    anc_between (anc0_of_child hj) te (by have := hAdte.le; omega) hle
                  have hp := next_sibling_par0 hpd h1te hAdte hAd hAi
                  exact no_next_upg_child_e2 I.r0p I.z2 (mem_children_iff.mpr ⟨by omega, hp⟩) he2i hute
              rw [this]
            · rw [if_neg hdb, if_neg hdb]
          have hKbeq : ∀ e ∈ Kb, σ.o e = ρ.o e := by
            intro e he
            have hek : e < k := (List.pairwise_append.mp hsortJ).2.2 e he k (by simp)
            have hech : e ∈ children M j := by rw [hKb]; exact List.mem_append_left _ he
            have hpe := (mem_children_iff.mp hech).2
            have heM := (mem_children hech).2
            have hje := (mem_children hech).1
            apply (hag e heM).1
            intro hde
            have hrke := (hRr h1).2.2 h2' j hj hjb e hech
            obtain ⟨_, hKKe, _, _⟩ := IH true e hrke hde (by omega)
            obtain ⟨te, h1te, hteq, hute, hAte, hnAte, _⟩ := hKKe
            have hle := later_sibling_ge hpe hpk hek hAte
            have hAj : Anc0 M j te :=
              anc_between (anc0_of_child hk) te (by have := hAte.le; omega) hle
            have hp := next_sibling_par0 hpe h1te hAte hnAte hAj
            exact no_next_upg_child_e2 I.r0p I.z2 (mem_children_iff.mpr ⟨by omega, hp⟩) he2j hute
          have hvle : σ.v i ≤ ρ.v i :=
            v_bump_mono_of_eqs h1 h2' (I.cons i hiM).2 (hEv i (by omega) (by omega)) hpar hA hLb hjb hLbeq
              (fun d _ => isOT_bumpTerm I.good i d) hKb hKbeq
              (fun d hd => I.good.ot_o d (mem_children (show d ∈ children M j by
                rw [hKb]; exact List.mem_append_left _ hd)).2)
              (hσo k hkM) (I.good.ot_o k hkM) hORk.1
          exact ⟨hri, hKK, fun _ => ⟨hvle, htop⟩, fun h => by cases h⟩
      | true =>
        by_cases hv : DepS M (SC2 M q r) false i
        · obtain ⟨hri, hKK, hvv, _⟩ := IH false i (by omega) hv hi
          obtain ⟨hvle, htop⟩ := hvv rfl
          refine ⟨hri, ?_, (fun h => by cases h), fun _ => ?_⟩
          · obtain ⟨t, h1t, htq, hut, hAt, hnAt, hcase⟩ := hKK
            exact ⟨t, h1t, htq, hut, hAt, hnAt, hcase.imp id (fun ⟨hd, hr'⟩ => ⟨hd, by omega⟩)⟩
          · have hclM := cl_nil_of_topped I.r0p I.z2 I.sd I.z1 I.be htop
            exact oRel_of_no_cl I.cons I.good hCN hGN hiM hiN hclM
              (by rw [hclN i (by omega) (by omega) (by omega)]; exact hclM) hvle
        · cases hD with
          | seed hs =>
            rcases hs with hA | ⟨_, hir⟩
            · have := hA.le; omega
            · subst hir; omega
          | ov hdv => exact absurd hdv hv
          | @ochild _ c hc hcb hcu hdc =>
            have hpc := (mem_children_iff.mp hc).2
            have hic := (mem_children hc).1
            have hcM := (mem_children hc).2
            have hrkc := hRc c hc hcb hcu
            have hir : i ≠ r := by intro e; subst e; omega
            have hcq : c < q := by
              by_contra hge
              have hAq : Anc0 M i q := anc_between (anc0_of_child hc) q (by omega) (by omega)
              have hAr : Anc0 M i r := anc0_par hAq (by omega) hpq
              have hArc : Anc0 M r c := hsub c (by omega) hcM
              have := (anc0_par hArc (by omega) hpc).le
              have := hAr.le
              omega
            obtain ⟨hrc, hKKc, _, hoc⟩ := IH true c hrkc hdc hcq
            have hORc := hoc rfl
            have hri : r < i := by
              have hArc : Anc0 M r c := hsub c hrc hcM
              have hle := (anc0_par hArc (by omega) hpc).le
              omega
            -- the children of `i` after the subtree of a changed child are topped upgrade targets
            have base : ∀ c t, par M 0 c = some i → 1 ≤ t → t ≤ q → upg M (t - 1) = some t →
                Anc0 M c (t - 1) → ¬ Anc0 M c t →
                (t = q ∨ (DepS M (SC2 M q r) false t ∧ rk false t < rk true i)) → ¬ Anc0 M i t →
                ChainK M (SC2 M q r) rk q true i ∧ ∀ c' ∈ children M i, c < c' → ¬ Counted M i c' := by
              intro c t hpc h1t htq hut hAt hnAt hcase hA
              have hAic : Anc0 M i (t - 1) := Anc0.trans (Anc0.step hpc (Anc0.refl i)) hAt
              refine ⟨⟨t, h1t, htq, hut, hAic, hA, hcase⟩, ?_⟩
              intro c' hc' hcc' _
              have hpc' := (mem_children_iff.mp hc').2
              have h1 := later_sibling_ge hpc hpc' hcc' hAt
              have h2' := desc_lt_end hAic hA h1t (anc0_of_child hc')
              omega
            have climb : ∀ m c t, q - t ≤ m → par M 0 c = some i → 1 ≤ t → t ≤ q → upg M (t - 1) = some t →
                Anc0 M c (t - 1) → ¬ Anc0 M c t →
                (t = q ∨ (DepS M (SC2 M q r) false t ∧ rk false t < rk true i)) →
                ChainK M (SC2 M q r) rk q true i ∧ ∀ c' ∈ children M i, c < c' → ¬ Counted M i c' := by
              intro m
              induction m with
              | zero =>
                intro c t hm hpc h1t htq hut hAt hnAt hcase
                apply base c t hpc h1t htq hut hAt hnAt hcase
                intro hA
                have hp := next_sibling_par0 hpc h1t hAt hnAt hA
                have htq' : t = q := by omega
                rw [htq', hpq] at hp
                exact hir (Option.some.inj hp).symm
              | succ m ihm =>
                intro c t hm hpc h1t htq hut hAt hnAt hcase
                by_cases hA : Anc0 M i t
                · have hpt := next_sibling_par0 hpc h1t hAt hnAt hA
                  have htq' : t ≠ q := by
                    intro e; rw [e, hpq] at hpt
                    exact hir (Option.some.inj hpt).symm
                  rcases hcase with e | ⟨hdt, hrt⟩
                  · exact absurd e htq'
                  obtain ⟨_, hKKt, hvt, _⟩ := IH false t hrt hdt (by omega)
                  obtain ⟨_, htop⟩ := hvt rfl
                  obtain ⟨t2, h1t2, ht2q, hut2, hAt2, hnAt2, hcase2⟩ := hKKt
                  have htt2 := hAt2.le
                  obtain ⟨hKK, haft⟩ := ihm t t2 (by omega) hpt h1t2 ht2q hut2 hAt2 hnAt2
                    (hcase2.imp id (fun ⟨hd, hr'⟩ => ⟨hd, by omega⟩))
                  refine ⟨hKK, ?_⟩
                  intro c' hc' hcc' hcnt
                  have hpc' := (mem_children_iff.mp hc').2
                  have h1 := later_sibling_ge hpc hpc' hcc' hAt
                  rcases Nat.eq_or_lt_of_le h1 with e | hlt
                  · have hisU : isUpg M t = true := by
                      unfold isUpg
                      rw [List.any_eq_true]
                      exact ⟨t - 1, List.mem_range.mpr (by omega), by simp [hut]⟩
                    rw [← e] at hcnt
                    exact hcnt.2 ⟨hisU, htop⟩
                  · exact haft c' hc' hlt hcnt
                · exact base c t hpc h1t htq hut hAt hnAt hcase hA
            obtain ⟨t, h1t, htq, hut, hAt, hnAt, hcase⟩ := hKKc
            obtain ⟨hKKi, hafter⟩ := climb (q - t) c t (le_refl _) hpc h1t htq hut hAt hnAt
              (hcase.imp id (fun ⟨hd, hr'⟩ => ⟨hd, by omega⟩))
            have hcCL : c ∈ CL M i := by
              unfold CL
              exact List.mem_filter.mpr ⟨hc, by simp only [decide_eq_true_eq]; exact ⟨hcb, hcu⟩⟩
            have hsortedCL : (CL M i).Pairwise (· < ·) := (children_sorted M i).filter _
            have hmaxCL : ∀ d ∈ CL M i, d ≤ c := by
              intro d hd
              by_contra hlt
              have hdcnt : Counted M i d := by simpa using (List.mem_filter.mp hd).2
              exact hafter d (cl_mem_children hd) (by omega) hdcnt
            have hsplit := split_last_max _ _ hsortedCL hcCL hmaxCL
            have hLeq : ∀ d ∈ (CL M i).filter (fun d => decide (d < c)), σ.o d = ρ.o d := by
              intro d hd
              have hd' := List.mem_filter.mp hd
              have hdlt : d < c := by simpa using hd'.2
              have hdch := cl_mem_children hd'.1
              have hdcnt : Counted M i d := by simpa using (List.mem_filter.mp hd'.1).2
              have hdM := (mem_children hdch).2
              apply (hag d hdM).1
              intro hdd
              have hpd := (mem_children_iff.mp hdch).2
              have hrkd := hRc d hdch hdcnt.1 hdcnt.2
              obtain ⟨_, hKKd, _, _⟩ := IH true d hrkd hdd (by omega)
              obtain ⟨td, h1td, htdq, hutd, hAtd, hnAtd, hcased⟩ := hKKd
              obtain ⟨_, haftd⟩ := climb (q - td) d td (le_refl _) hpd h1td htdq hutd hAtd hnAtd
                (hcased.imp id (fun ⟨hd2, hr'⟩ => ⟨hd2, by omega⟩))
              exact haftd c hc hdlt ⟨hcb, hcu⟩
            have hvi : σ.v i = ρ.v i := (hag i hiM).2 hv
            have hOR := frame_last_mono I.cons I.good hCN hGN hiM hiN
              (hclN i (by omega) (by omega) (by omega)) hvi hsplit hLeq hORc
            exact ⟨hri, hKKi, (fun h => by cases h), fun _ => hOR⟩
  exact fun b i hD hi hrk => key (rk b i) b i (le_refl _) hD hi hrk

#print axioms c2_chain

/-- **Field 2 of `C2Kids6` holds at every `t = 2` step in the case C2** (no hypothesis on the shape). -/
theorem t2C2Kids7_holds {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) :
    T2C2Kids7 M ρ r L q := by
  intro n hn σ hCN hGN Lc0 c0 hT _ _ s y hsy hy
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hc0CL : c0 ∈ CL M r := by rw [hT]; simp
  have hc0c := cl_mem_children hc0CL
  have hc0M : c0 < M.length := (mem_children hc0c).2
  have hc0cnt : Counted M r c0 := by simpa using (List.mem_filter.mp hc0CL).2
  have hc0qne : c0 ≠ q := by
    intro heq
    exact hncl ⟨Lc0, by rw [← heq]; exact hT⟩
  have hxr : r + L ∉ children M r := by
    intro hc
    have hp := (mem_children_iff.mp hc).2
    rw [hq] at hp
    exact hqr (Option.some.inj hp)
  have hmax : ∀ d ∈ children M r, d ≤ q := by
    intro d hd
    by_contra hlt
    have hdM := (mem_children hd).2
    have hdx : d ≠ r + L := fun heq => hxr (heq ▸ hd)
    have hpd := (mem_children_iff.mp hd).2
    have h1 := ((par0_spec M).mp hpd).2.2 q (by omega) (by omega)
    have h2' := ((par0_spec M).mp hq).2.1
    have h3 := ((par0_spec M).mp hq).2.2 d (by omega) (by omega)
    omega
  have hc0q : c0 < q := lt_of_le_of_ne (hmax c0 hc0c) hc0qne
  have hrk := (I.rank r hrM).2.1 c0 hc0c hc0cnt.1 hc0cnt.2
  by_cases hD : DepS M (SC2 M q r) true c0
  · obtain ⟨_, _, _, ho⟩ := c2_chain hM hS I hz h2 hlen hr hq hqr hn hCN hGN true c0 hD hc0q hrk
    exact (ho rfl).2 s y hsy hy
  · have hag := C_dep_agree hM hS I hz h2 hlen hr hq hqr hn hCN
    exact ⟨y, by rw [← (hag c0 hc0M).1 hD]; exact hsy, le_refl _⟩

#print axioms t2C2Kids7_holds

/-- **`C2Kids6` holds at every `t = 2` step.** -/
theorem c2Kids6_holds {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2) : C2Kids6 M ρ :=
  c2Kids6_of7 hM hS I hz h2 (fun r L q _ hlen hr hq hqr hncl _ =>
    t2C2Kids7_holds hM hS I hz h2 hlen hr hq hqr hncl)

/-- **The hypothesis `hK6` of `translation_order_res30` holds.** -/
theorem hK6_holds : T2AtV3 (fun M ρ => C2Kids6 M ρ) :=
  fun M ρ rk C hz h2 => c2Kids6_holds C.std C.ne (coreW C.S C.I) hz h2

#print axioms c2Kids6_holds
#print axioms hK6_holds

end Ytosk.AQS
