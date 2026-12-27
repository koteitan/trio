import Inverse.WeakForm

/-! # The normalizer fixes terms satisfying the outer summand condition -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}


theorem allGe_prefix {a P s y c' : T} (hb : Form (psi a (app P (psi s y c')) z))
    (hP : P ≠ z) (hs : ¬ s < a) (hPy : P < y) : AllGe (succ s) P := by
  have hot := (cons_iff.mp hb).2.1
  have hcomp : Flat a (app P (psi s y c')) := (cons_iff.mp hb).2.2.2.2
  apply allGe_of_summands
  intro p hp hlt
  obtain ⟨s', y'', rfl⟩ := mem_summands hp
  have hge : psi s y z ≤ psi s' y'' z := by simpa [head] using hot.ge hp
  have hs'le : s' ≤ s := by
    have : s' < succ s := by
      rw [Om, T.psi_lt_psi] at hlt
      rcases hlt with h | ⟨_, h⟩ | ⟨_, _, h⟩
      · exact h
      · exact absurd h (T.not_lt_z _)
      · exact absurd h (T.not_lt_z _)
    exact lt_succ_iff.mp this
  have hyy : s' = s ∧ y ≤ y'' := by
    rcases (le_iff _ _).mp hge with h | h
    · rw [psi_lt_psi_z_iff] at h
      rcases h with h | ⟨rfl, h⟩
      · exact absurd h (not_lt_of_ge hs'le)
      · exact ⟨rfl, le_of_lt h⟩
    · simp only [psi.injEq, and_true] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, le_refl _⟩
  obtain ⟨rfl, hyy⟩ := hyy
  have hlt2 : y'' < app P (psi s' y c') := by
    apply hcomp _ hs
    rw [summands_app];exact List.mem_append_left _ hp
  obtain ⟨d, hd, _⟩ := decomp hP (lt_of_lt_of_le hPy hyy) hlt2
  have h1 := size_summand_le hp
  have h2 : size y'' = size P + size d := by rw [hd, size_app]
  simp only [size] at h1
  omega

/-- The fold of `sp` over a standard argument `P + c` reproduces it. -/
theorem sp_fold {a : T} : ∀ (c P : T), Form (psi a (app P c) z) → sp a P c = psi a (app P c) z
  | z, P, _ => by simp [sp]
  | psi s y c', P, hb => by
    have hot := (cons_iff.mp hb).2.1
    have hpre : Form (app P (psi s y z)) := by
      have : app P (psi s y c') = app (app P (psi s y z)) c' := by rw [app_assoc]; simp
      rw [this] at hot; exact hot.left
    have hnext : Form (psi a (app (app P (psi s y z)) c') z) := by
      have : app (app P (psi s y z)) c' = app P (psi s y c') := by rw [app_assoc]; simp
      rw [this]; exact hb
    have ih := sp_fold c' (app P (psi s y z)) hnext
    have happ : app (app P (psi s y z)) c' = app P (psi s y c') := by rw [app_assoc]; simp
    simp only [sp]
    split
    · rename_i htrig
      obtain ⟨hPy, hΩ⟩ := htrig
      have hPy' : P < y := hPy
      have hs : ¬ s < a := by
        intro hsa
        have : psi a z z < psi s y c' := hΩ
        rw [T.psi_lt_psi] at this
        rcases this with h | ⟨rfl, _⟩ | ⟨rfl, _, _⟩
        · exact lt_asymm h hsa
        · exact lt_irrefl _ hsa
        · exact lt_irrefl _ hsa
      have hyot := (cons_iff.mp hot.right).2.1
      have hyb : y < app P (psi s y c') := by
        apply (cons_iff.mp hb).2.2.2.2 _ hs
        rw [summands_app]
        exact List.mem_append_right _ List.mem_cons_self
      -- the low part of `y` is below `Ω_{s+1}`
      have hlow : ∀ d, y = app P d → d < psi s y c' → cut (add s one) y = P := by
        intro d hd hdlt
        rw [add_one_eq_app,← succ]
        by_cases hP : P = z
        · subst hP
          simp only [app_z] at hd; subst hd
          apply cut_allLt
          apply hyot.low
          have h1 : head y ≤ psi s y z := by
            have := head_le_of_lt hdlt; simpa [head] using this
          exact lt_of_le_of_lt h1 (by rw [Om, psi_lt_psi_z_iff]; exact Or.inl (lt_succ_self s))
        · rw [hd]
          apply cut_app _ (allGe_prefix hb hP hs hPy')
          have hdot : Form d := by rw [hd] at hyot; exact hyot.right
          apply hdot.low
          have h1 : head d ≤ psi s y z := by
            have := head_le_of_lt hdlt; simpa [head] using this
          exact lt_of_le_of_lt h1 (by rw [Om, psi_lt_psi_z_iff]; exact Or.inl (lt_succ_self s))
      obtain ⟨d, hd, hdlt⟩ : ∃ d, y = app P d ∧ d < psi s y c' := by
        by_cases hP : P = z
        · subst hP; exact ⟨y, by simp, by simpa using hyb⟩
        · exact decomp hP hPy' hyb
      rw [hlow d hd hdlt]
      have hsub : sub (psi s y z) (psi s P z) = psi s y z := by
        simp only [sub]
        have : lt (psi s P z) (psi s y z) = true := by
          show psi s P z < psi s y z
          rw [psi_lt_psi_z_iff]; exact Or.inr ⟨rfl, hPy'⟩
        rw [if_pos this]
      rw [hsub, hpre.sum, ih, happ]
    · rw [hpre.sum, ih, happ]


theorem Form.fixed (hx : Form x) : sf x = x := by
  induction hx with
  | zero => rfl
  | @cons a b c ha hb hc hl hf ia ib ic =>
    have h : sp a z b = psi a b z := sp_fold b z (.cons ha hb .zero (z_le _) hf)
    rw [sf,ia,ib,ic,h]
    exact (show Form (app (psi a b z) c) from .cons ha hb hc hl hf).sum

#print axioms Form.fixed
end Ytosk.Inverse.Weak
