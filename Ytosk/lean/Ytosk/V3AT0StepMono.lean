/-
**One step of `spArg` is monotone in the state, and in the child for equal subscripts
（2026-11-15、agents/…/t0-absorb/bump-mono）。**

`bump-mono`（`T = M.take x` から `N = M[n]` への単調性）の道で要る項の補題。
`step v B s y z` は、引き金（`B < y` かつ `Ω_v < ψ_s(y)`）なら `H s y`、そうでなければ `B + ψ_s(y)`。

- `step_mono_child`: 添字が同じ子 `ψ_s(y′) ≤ ψ_s(y)` について `step v B s y′ ≤ step v B s y`。
  （添字が違うと偽: `v = 0`、`B = 0`、子 `ψ_0(Ω_2) < ψ_1(1)`。総当たり `mono_terms.py`。）
- `step_mono_state`: 状態 `B ≤ B2` について `step v B s y ≤ step v B2 s y`。
- `step_mono_leaf`: 葉の子 `ψ_{w′}(0) ≤ ψ_w(0)` は引き金を引かないので、添字が違っても単調。
-/
import Ytosk.V3AT0NotBump

namespace Ytosk.AT0

open T Ytosk

/-- A state is below the state plus a summand. -/
theorem le_add_self' (b c : T) : b ≤ add b c := by
  have := add_le_add_left b (z_le c)
  rwa [add_z_right] at this

/-- **One step is monotone in the child, for the same subscript.** -/
theorem step_mono_child {v B s y' y : T} (hc' : isOT (psi s y' z) = true) (hc : isOT (psi s y z) = true)
    (hyy : y' ≤ y) : step v B s y' z ≤ step v B s y z := by
  have hcc : psi s y' z ≤ psi s y z := psi_le_psi_arg hyy
  unfold step
  by_cases ht' : lt B y' = true ∧ lt (psi v z z) (psi s y' z) = true
  · have ht : lt B y = true ∧ lt (psi v z z) (psi s y z) = true :=
      ⟨lt_of_lt_of_le (show B < y' from ht'.1) hyy, lt_of_lt_of_le (show psi v z z < psi s y' z from ht'.2) hcc⟩
    rw [if_pos ht', if_pos ht]
    exact H_mono hc' hc hyy
  · rw [if_neg ht']
    by_cases ht : lt B y = true ∧ lt (psi v z z) (psi s y z) = true
    · rw [if_pos ht]
      exact le_trans (add_le_add_left B hcc) (add_le_H hc ht.1)
    · rw [if_neg ht]
      exact add_le_add_left B hcc

/-- **One step is monotone in the state.** -/
theorem step_mono_state {v B B2 s y : T} (hB2 : isOT B2 = true) (hc : isOT (psi s y z) = true)
    (hle : B ≤ B2) : step v B s y z ≤ step v B2 s y z := by
  unfold step
  by_cases ht2 : lt B2 y = true ∧ lt (psi v z z) (psi s y z) = true
  · have ht : lt B y = true ∧ lt (psi v z z) (psi s y z) = true :=
      ⟨lt_of_le_of_lt hle (show B2 < y from ht2.1), ht2.2⟩
    rw [if_pos ht, if_pos ht2]
  · rw [if_neg ht2]
    by_cases ht : lt B y = true ∧ lt (psi v z z) (psi s y z) = true
    · rw [if_pos ht]
      -- `B` triggers and `B2` does not: `y ≤ B2`
      have hyB2 : y ≤ B2 := by
        rcases lt_or_ge B2 y with h | h
        · exact absurd ⟨h, ht.2⟩ ht2
        · exact h
      set hi := (split y (psi (succ s) z z)).1 with hhi
      have hsplit := split_app (psi (succ s) z z) y
      have hhiy : hi ≤ y := by
        conv_rhs => rw [← hsplit]
        exact le_app_self _ _
      have hcθ : psi s y z < psi (succ s) z z := psi_lt_psi_z_iff.mpr (Or.inl (lt_succ_self s))
      have hge : ∀ q ∈ summands hi, psi s y z ≤ q := fun q hq =>
        le_of_lt (lt_of_lt_of_le hcθ (not_lt.mp (split_fst_ge (psi (succ s) z z) y q hq)))
      have h1 : H s y ≤ app hi (psi s y z) := by
        rw [H_eq hc]
        apply app_le_app_left
        split
        · exact z_le _
        · exact le_refl _
      have h2 : app hi (psi s y z) = add hi (psi s y z) := (add_eq_app_of_ge ⟨s, y, rfl⟩ hi hge).symm
      rw [h2] at h1
      exact le_trans h1 (add_le_add_right (psi s y z) hB2 hc (le_trans hhiy hyB2))
    · rw [if_neg ht]
      exact add_le_add_right (psi s y z) hB2 hc hle

/-- **A leaf child never triggers**: the step is monotone in the subscript of a leaf. -/
theorem step_mono_leaf {v B w' w : T} (hww : w' ≤ w) : step v B w' z z ≤ step v B w z z := by
  rw [step_leaf, step_leaf]
  apply add_le_add_left
  rcases (le_iff _ _).mp hww with h | rfl
  · exact le_of_lt (psi_lt_psi_z_iff.mpr (Or.inl h))
  · exact le_refl _

end Ytosk.AT0

#print axioms Ytosk.AT0.step_mono_child
#print axioms Ytosk.AT0.step_mono_state
#print axioms Ytosk.AT0.step_mono_leaf
