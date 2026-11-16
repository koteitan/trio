import Ytosk.SP

namespace Ytosk.InvW
open T

/-- Appending the zero-argument summand stays below addition of the nonzero-argument summand. -/
theorem app_om_lt_add {B s y : T} (hy0 : y ≠ z) :
    app B (psi s z z) < add B (psi s y z) := by
  have hzy : z < y := lt_of_le_of_ne (z_le _) (Ne.symm hy0)
  induction B with
  | z =>
    change psi s z z < psi s y z
    rw [T.psi_lt_psi]
    exact Or.inr (Or.inl ⟨rfl, hzy⟩)
  | psi a b c _ _ ih =>
    simp only [app, add]
    split
    · rename_i hh
      change psi a b z < psi s y z at hh
      rw [T.psi_lt_psi] at hh ⊢
      rcases hh with ha | ⟨ha, hb⟩ | ⟨_, _, hz⟩
      · exact Or.inl ha
      · exact Or.inr (Or.inl ⟨ha, hb⟩)
      · exact False.elim (T.not_lt_z _ hz)
    · rw [T.psi_lt_psi]
      exact Or.inr (Or.inr ⟨rfl, rfl, ih⟩)

/-- The weakened bound B + Omega_s is strictly below the rewritten state. -/
theorem app_om_lt_H {B s y : T} (hy : isOT (psi s y z) = true) (hb : B < y) :
    app B (psi s z z) < H s y := by
  have hy0 : y ≠ z := by
    intro he
    subst y
    exact T.not_lt_z _ hb
  exact lt_of_lt_of_le (app_om_lt_add hy0) (add_le_H hy hb)

/-- Both alternatives imply the enlarged bound. -/
theorem alt2_le_app {g B u a s : T}
    (h : g ≤ B ∨ (u ≠ a ∧ g ≤ app B (psi s z z))) :
    g ≤ app B (psi s z z) := by
  rcases h with h | ⟨_, h⟩
  · exact le_trans h (le_app_self _ _)
  · exact h

end Ytosk.InvW

#print axioms Ytosk.InvW.app_om_lt_add
#print axioms Ytosk.InvW.app_om_lt_H
