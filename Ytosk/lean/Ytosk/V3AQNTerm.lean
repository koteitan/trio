/-
**qn (t = 2): term lemmas for the components of `s′ = V + ω^X` against `v_M(q) = V + ω^(X+1)` (agent QN, 2026-11-15).**

`ω^X = ψ_s(A)` and `ω^(X+1) = ψ_s(A+1)` (`omega_succ_form`). No term lies strictly between `ψ_s(A)` and `ψ_s(A+1)` as a
single summand, so every term of the interval `[V + ω^X, V + ω^(X+1))` contains the summand `ψ_s(A)`
(`size_between_add`). A component `g` of `ω^X` is smaller in size than `ω^X`, so its level is not in this interval:
`g ≤ Ω_{V+ω^(X+1)}` gives `g ≤ Ω_{V+ω^X}` (`le_Om_of_size`).
The components of `ω^X` are components of `ω^(X+1)`, or `A` with `A+1` a component of `ω^(X+1)` (`comps_omega_succ`).
-/
import Ytosk.V3OmegaComps

namespace Ytosk.AQN
open T

/-- A term between `ψ_s(A)` and `ψ_s(A+1)` starts with the summand `ψ_s(A)`. -/
theorem head_between {s A t : T} (h1 : t < psi s (succ A) z) (h2 : ¬ t < psi s A z) :
    ∃ e, t = psi s A e := by
  cases t with
  | z => exact absurd (T.z_lt_psi _ _ _) h2
  | psi c d e =>
    rw [T.psi_lt_psi] at h1 h2
    rcases h1 with h | ⟨rfl, h⟩ | ⟨_, _, h⟩
    · exact absurd (Or.inl h) h2
    · rcases (le_iff _ _).mp (lt_succ_iff.mp h) with h' | rfl
      · exact absurd (Or.inr (Or.inl ⟨rfl, h'⟩)) h2
      · exact ⟨e, rfl⟩
    · exact absurd h (T.not_lt_z _)

/-- **Every term of `[V + ψ_s(A), V + ψ_s(A+1))` is at least as large in size as `ψ_s(A)`** (it contains this
summand). No standard-form hypothesis. -/
theorem size_between_add {s A : T} : ∀ (V t : T), t < add V (psi s (succ A) z) → ¬ t < add V (psi s A z) →
    size (psi s A z) ≤ size t
  | z, t, h1, h2 => by
    simp only [add] at h1 h2
    obtain ⟨e, rfl⟩ := head_between h1 h2
    simp only [size]; omega
  | psi d e f, t, h1, h2 => by
    have haa : psi s A z < psi s (succ A) z := T.psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, lt_succ_self A⟩))
    simp only [add] at h1 h2
    by_cases hlt : lt (psi d e z) (psi s A z) = true
    · rw [if_pos hlt] at h2
      have hlt' : lt (psi d e z) (psi s (succ A) z) = true := T.lt_trans' hlt haa
      rw [if_pos hlt'] at h1
      obtain ⟨e', rfl⟩ := head_between h1 h2
      simp only [size]; omega
    · rw [if_neg hlt] at h2
      by_cases hlt' : lt (psi d e z) (psi s (succ A) z) = true
      · rw [if_pos hlt'] at h1
        obtain ⟨e0, he0⟩ := head_between hlt' hlt
        injection he0 with hd he _
        subst hd; subst he
        cases t with
        | z => exact absurd (T.z_lt_psi _ _ _) h2
        | psi c d' e' =>
          rw [T.psi_lt_psi] at h1 h2
          rcases h1 with h | ⟨rfl, h⟩ | ⟨_, _, h⟩
          · exact absurd (Or.inl h) h2
          · rcases (le_iff _ _).mp (lt_succ_iff.mp h) with h' | rfl
            · exact absurd (Or.inr (Or.inl ⟨rfl, h'⟩)) h2
            · simp only [size]; omega
          · exact absurd h (T.not_lt_z _)
      · rw [if_neg hlt'] at h1
        cases t with
        | z => exact absurd (T.z_lt_psi _ _ _) h2
        | psi c d' e' =>
          rw [T.psi_lt_psi] at h1 h2
          rcases h1 with h | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩
          · exact absurd (Or.inl h) h2
          · exact absurd (Or.inr (Or.inl ⟨rfl, h⟩)) h2
          · have h2' : ¬ e' < add f (psi s A z) := fun hh => h2 (Or.inr (Or.inr ⟨rfl, rfl, hh⟩))
            have := size_between_add f e' h h2'
            simp only [size] at this ⊢; omega

/-- **`ω^X = ψ_s(A)` and `ω^(X+1) = ψ_s(A+1)`** for the same `s`, `A`. -/
theorem omega_succ_form {X : T} (hX : isOT X = true) :
    ∃ s A, omega X = psi s A z ∧ omega (succ X) = psi s (succ A) z := by
  by_cases hE : X < E0
  · have hE' : succ X < E0 := by
      cases X with
      | z => exact T.psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, T.z_lt_psi _ _ _⟩))
      | psi a b c =>
        simp only [succ, app_psi]
        unfold E0 at hE ⊢
        rw [T.psi_lt_psi] at hE ⊢
        rcases hE with h | ⟨rfl, h⟩ | ⟨_, _, h⟩
        · exact absurd h (T.not_lt_z _)
        · exact Or.inr (Or.inl ⟨rfl, h⟩)
        · exact absurd h (T.not_lt_z _)
    exact ⟨z, X, omega_small hE, omega_small hE'⟩
  · cases X with
    | z => exact absurd (show (z : T) < E0 from T.z_lt_psi _ _ _) hE
    | psi s b c =>
      have hX' : isOT (psi s b (app c one)) = true := isOT_succ hX
      have hE' : ¬ psi s b (app c one) < E0 := fun h => hE (lt_trans (lt_succ_self _) h)
      refine ⟨s, _, omega_big hX hE, ?_⟩
      show omega (psi s b (app c one)) = _
      rw [omega_big hX' hE']
      by_cases hlo : (split b (psi (succ s) z z)).2 = z
      · rw [if_pos hlo, if_pos hlo]; simp only [succ, app_assoc]
      · rw [if_neg hlo, if_neg hlo]; simp only [succ, app_assoc, app_psi]

/-- `W` is not larger in size than `V + W`. -/
theorem size_le_add {W : T} : ∀ V : T, size W ≤ size (add V W)
  | z => by simp [add]
  | psi d e f => by
    cases W with
    | z => simp [size]
    | psi a b c =>
      simp only [add]
      split
      · exact Nat.le_refl _
      · have := size_le_add (W := psi a b c) f
        simp only [size] at this ⊢; omega

/-- **A term smaller in size than `ω^X` and below `V + ω^(X+1)` is below `V + ω^X`.** -/
theorem lt_add_omega_of_size {V X t : T} (hX : isOT X = true) (hsz : size t < size (omega X))
    (h : t < add V (omega (succ X))) : t < add V (omega X) := by
  obtain ⟨s, A, h1, h2⟩ := omega_succ_form hX
  rw [h2] at h; rw [h1] at hsz ⊢
  by_contra hn
  have := size_between_add V t h hn
  omega

/-- **For a term `g` smaller in size than `ω^X`: `g ≤ Ω_{V+ω^(X+1)}` gives `g ≤ Ω_{V+ω^X}`.** -/
theorem le_Om_of_size {V X g : T} (hX : isOT X = true) (hsz : size g < size (omega X))
    (h : g ≤ psi (add V (omega (succ X))) z z) : g ≤ psi (add V (omega X)) z z := by
  cases g with
  | z => exact z_le _
  | psi c d e =>
    rcases (le_iff _ _).mp h with h | h
    · rw [T.psi_lt_psi] at h
      rcases h with h | ⟨_, h⟩ | ⟨_, _, h⟩
      · have hc : size c < size (omega X) := by simp only [size] at hsz; omega
        exact le_of_lt (T.psi_lt_psi.mpr (Or.inl (lt_add_omega_of_size hX hc h)))
      · exact absurd h (T.not_lt_z _)
      · exact absurd h (T.not_lt_z _)
    · exfalso
      injection h with hc _ _
      obtain ⟨s, A, h1, h2⟩ := omega_succ_form hX
      have h3 := size_le_add (W := omega (succ X)) V
      rw [← hc, h2] at h3
      rw [h1] at hsz
      simp only [size, succ, size_app, one] at h3 hsz
      omega

/-- **The components of `ω^X`** are components of `ω^(X+1)`, or the argument `A` with `A+1` a component of
`ω^(X+1)`. -/
theorem comps_omega_succ {X : T} (hX : isOT X = true) {u g : T} (hg : g ∈ comps u (omega X)) :
    g ∈ comps u (omega (succ X)) ∨ succ g ∈ comps u (omega (succ X)) := by
  obtain ⟨s, A, h1, h2⟩ := omega_succ_form hX
  rw [h1] at hg; rw [h2]
  simp only [comps, List.append_nil] at hg ⊢
  by_cases hs : lt s u = true
  · rw [if_pos hs] at hg; simp at hg
  · rw [if_neg hs] at hg ⊢
    simp only [List.mem_cons, List.mem_append] at hg ⊢
    rcases hg with rfl | hg | hg
    · right; left; rfl
    · left; right; left; rw [succ, comps_app]; exact List.mem_append_left _ hg
    · left; right; right; exact hg

/-- The components of `W` are components of `V + W`. -/
theorem comps_add_right (u : T) {W g : T} (hg : g ∈ comps u W) : ∀ V : T, g ∈ comps u (add V W)
  | z => by simpa [add] using hg
  | psi d e f => by
    cases W with
    | z => simp [comps] at hg
    | psi a b c =>
      simp only [add]
      split
      · exact hg
      · simp only [comps, List.mem_append]; right; exact comps_add_right u hg f

/-- **Below `B + c`**: at most `B`, or `B` followed by a term below `c`. -/
theorem lt_app_cases : ∀ (B : T) {g c : T}, g < app B c → g ≤ B ∨ ∃ g', g = app B g' ∧ g' < c
  | z, g, c, h => Or.inr ⟨g, rfl, h⟩
  | psi a b f, g, c, h => by
    cases g with
    | z => exact Or.inl (z_le _)
    | psi a' b' f' =>
      simp only [app_psi] at h
      rw [T.psi_lt_psi] at h
      rcases h with h | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩
      · exact Or.inl (le_of_lt (T.psi_lt_psi.mpr (Or.inl h)))
      · exact Or.inl (le_of_lt (T.psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, h⟩))))
      · rcases lt_app_cases f h with h' | ⟨g', rfl, hg'⟩
        · left
          rcases (le_iff _ _).mp h' with h'' | rfl
          · exact le_of_lt (T.psi_lt_psi.mpr (Or.inr (Or.inr ⟨rfl, rfl, h''⟩)))
          · exact le_refl _
        · exact Or.inr ⟨g', rfl, hg'⟩

#print axioms size_between_add
#print axioms omega_succ_form
#print axioms le_Om_of_size
#print axioms comps_omega_succ
#print axioms comps_add_right
#print axioms lt_app_cases

end Ytosk.AQN
