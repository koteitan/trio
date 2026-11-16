/-
**A term between `B + x` and `B + w` is `B + γ` with `x < γ ≤ w`** (2026-11-16, repair of the field `fc` of `Inv3V3`).

`lt` is lexicographic on (subscript, argument, rest) and `app (psi a b c) x = psi a b (app c x)`, so a term `C` with
`app B x < C ≤ app B w` keeps the summands of `B` and differs only after them. With `comps_app` the components of `B`
are then components of `C`, and the components of the new child are dominated in `comps u γ ⊆ comps u C` by its `◁`
relation. This fills the range `B + c′ < C < B + Ω_s` that the weak `FrameDom` (only `C ≥ B + Ω_s`) leaves in
`prel_tn_dom` (agents/std-has-inv/README.md).
-/
import Ytosk.OTLemmas

namespace Ytosk.InvW
open T

/-- **`app B x < C ≤ app B w` gives `C = app B γ` with `x < γ ≤ w`.** -/
theorem app_between : ∀ (B : T) {x w C : T}, app B x < C → C ≤ app B w → ∃ γ, C = app B γ ∧ x < γ ∧ γ ≤ w
  | z, _, _, C, h1, h2 => ⟨C, rfl, h1, h2⟩
  | psi a b c, x, w, C, h1, h2 => by
    cases C with
    | z => exact absurd h1 (T.not_lt_z _)
    | psi d e f =>
      have h1' : psi a b (app c x) < psi d e f := h1
      have h2' : psi d e f ≤ psi a b (app c w) := h2
      rw [psi_lt_psi] at h1'
      have hd : d = a ∧ e = b ∧ f ≤ app c w := by
        rcases (le_iff _ _).mp h2' with h | h
        · rw [psi_lt_psi] at h
          rcases h with h | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩
          · exfalso
            rcases h1' with h' | ⟨rfl, _⟩ | ⟨rfl, _, _⟩
            · exact lt_irrefl' _ (lt_trans h h')
            · exact lt_irrefl' _ h
            · exact lt_irrefl' _ h
          · exfalso
            rcases h1' with h' | ⟨_, h'⟩ | ⟨_, rfl, _⟩
            · exact lt_irrefl' _ h'
            · exact lt_irrefl' _ (lt_trans h h')
            · exact lt_irrefl' _ h
          · exact ⟨rfl, rfl, Or.inl h⟩
        · simp only [psi.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨rfl, rfl, Or.inr rfl⟩
      obtain ⟨rfl, rfl, hf⟩ := hd
      have hx : app c x < f := by
        rcases h1' with h | ⟨_, h⟩ | ⟨_, _, h⟩
        · exact absurd h (lt_irrefl' _)
        · exact absurd h (lt_irrefl' _)
        · exact h
      obtain ⟨γ, rfl, hxg, hgw⟩ := app_between c hx hf
      exact ⟨γ, rfl, hxg, hgw⟩

/-- **The components of `C = app B γ`.** -/
theorem comps_of_between {B x w C : T} (h1 : app B x < C) (h2 : C ≤ app B w) (u : T) :
    ∃ γ, x < γ ∧ γ ≤ w ∧ comps u C = comps u B ++ comps u γ := by
  obtain ⟨γ, rfl, hx, hw⟩ := app_between B h1 h2
  exact ⟨γ, hx, hw, comps_app u B γ⟩

end Ytosk.InvW

#print axioms Ytosk.InvW.app_between
#print axioms Ytosk.InvW.comps_of_between
