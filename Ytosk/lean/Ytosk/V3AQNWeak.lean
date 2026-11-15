/-
**qn (t = 2): a true form of `T2VRAQNDom`, proved with no open lemma (agent QN, 2026-11-15).**

`T2VRAQNDom` is false on a standard matrix (`V3AQNCexQN.lean`): a component of `s′ = v_N(q)` at a path level of `r` can
have the form `B + g′` (`B` the state before `q`, `g′ ≠ 0`). What the standard form of the columns above `r` gives
(`qn_omega_comp_lt`) is the bound `B + Ω_{v(q)}`, and the size argument of `V3AQNTerm` lowers it to `B + Ω_{s′}`:

  `T2VRAQNDomW`: at every level `u ≤ V` of `r`, a component `g` of `s′` is `≤ B + Ω_{s′}` or below a component of `V`
  at `u`.

`t2VRAQNDomW_holds` proves it for every `Lc`, with no open lemma. `t2VRAQNDomW_of` shows that it follows from
`T2VRAQNDom`: it weakens the two bounds `g ≤ Ω_{s′}`, `g ≤ B` to `g ≤ B + Ω_{s′}`.
The same bound at the cuts at or above a level of `r`: `t2SeedQNDomFW_holds`.
`QVRAtW` is the corresponding one-frame condition (a candidate weak form of `VSmallRAll`), and `qVRAtW_seed_qn` shows that
`T2VRAQNDomW` is this condition at the seed frame `(r, Lc, q)` of `N = M[n]`.
-/
import Ytosk.V3AQNCorner

namespace Ytosk.AQN
open T Classical V3Main V3Main.SeedPF WfExQ1 WfExQ2

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **The weak form of `T2VRAQNDom`**: at the levels `u ≤ V` of `r`, a component of `s′` is at most `B + Ω_{s′}` or
below a component of `V` at `u`. -/
def T2VRAQNDomW (M : Mat) (ρ : Valn) (r L q : Nat) (Lc : List Nat) : Prop :=
  ∀ u, LevAt M ρ r u → ¬ lt (ρ.v r) u = true → ∀ g ∈ comps u (qnS M ρ r L q),
    g ≤ app (t2B (ρ.v r) ρ Lc) (psi (qnS M ρ r L q) z z) ∨ ∃ d ∈ comps u (ρ.v r), g ≤ d

/-- A component `g` of `ω^S` below `B + Ω_{V+ω^(S+1)}` is below `B + Ω_{V+ω^S}`. -/
theorem lt_app_Om_of_size {V S B vq g u : T} (hSot : isOT S = true) (hvq : vq = add V (omega (succ S)))
    (hg : g ∈ comps u (omega S)) (hlt : g < app B (psi vq z z)) :
    g < app B (psi (add V (omega S)) z z) := by
  have hsz := size_comps hg
  rcases lt_app_cases B hlt with h | ⟨g', rfl, hg'⟩
  · by_cases hB : B = z
    · subst hB
      rcases (le_iff _ _).mp h with h2 | h2
      · exact absurd h2 (T.not_lt_z _)
      · rw [h2]; exact T.z_lt_psi _ _ _
    · exact lt_of_le_of_lt h (lt_app_left hB (by simp))
  · rw [app_lt_app_left_iff]
    cases g' with
    | z => exact T.z_lt_psi _ _ _
    | psi c d e =>
      rw [T.psi_lt_psi] at hg'
      rcases hg' with h | ⟨_, h⟩ | ⟨_, _, h⟩
      · have hc : size c < size (omega S) := by
          rw [size_app] at hsz; simp only [size] at hsz; omega
        rw [hvq] at h
        exact T.psi_lt_psi.mpr (Or.inl (lt_add_omega_of_size hSot hc h))
      · exact absurd h (T.not_lt_z _)
      · exact absurd h (T.not_lt_z _)

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
  {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
  (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {Lc : List Nat} (hCL : CL M r = Lc ++ [q])
include hM hS I hlen hr hq hqr hCL

/-- **`T2VRAQNDomW` holds** (qn, every `Lc`; no open lemma). -/
theorem t2VRAQNDomW_holds : T2VRAQNDomW M ρ r L q Lc := by
  obtain ⟨hSot, hvq⟩ := qn_vq_eq hM hS I hlen hr hq hqr
  intro u hu huV g hg
  unfold qnS at hg
  rcases comps_add u _ _ g hg with h | h
  · exact Or.inr ⟨g, h, le_refl _⟩
  · exact Or.inl (le_of_lt (lt_app_Om_of_size hSot hvq h
      (qn_omega_comp_lt hM hS I hlen hr hq hqr hCL u hu huV g h)))

/-- **The same bound at the cuts at or above a level of `r`** (qn): a component of `s′` at such a cut `u ≤ V` is at
most `B + Ω_{s′}` or below a component of `V` at `u`. -/
theorem t2SeedQNDomFW_holds :
    ∀ u, ¬ lt (ρ.v r) u = true → ∀ u0, LevAt M ρ r u0 → u0 ≤ u → ∀ g ∈ comps u (qnS M ρ r L q),
      g ≤ app (t2B (ρ.v r) ρ Lc) (psi (qnS M ρ r L q) z z) ∨ ∃ d ∈ comps u (ρ.v r), g ≤ d := by
  obtain ⟨hSot, hvq⟩ := qn_vq_eq hM hS I hlen hr hq hqr
  intro u huV u0 hu0 hle g hg
  unfold qnS at hg
  rcases comps_add u _ _ g hg with h | h
  · exact Or.inr ⟨g, h, le_refl _⟩
  · have hu0V : ¬ lt (ρ.v r) u0 = true := fun hlt => huV (lt_of_lt_of_le hlt hle)
    exact Or.inl (le_of_lt (lt_app_Om_of_size hSot hvq h
      (qn_omega_comp_lt hM hS I hlen hr hq hqr hCL u0 hu0 hu0V g (comps_mono hle h))))

/-- **`T2VRAQNDom` gives `T2VRAQNDomW`** (qn): the weak form replaces the bounds `g ≤ Ω_{s′}`, `g ≤ B` by
`g ≤ B + Ω_{s′}`. -/
theorem t2VRAQNDomW_of (h : T2VRAQNDom M ρ r L q Lc) : T2VRAQNDomW M ρ r L q Lc := by
  have hBge := qn_B_ge hM hS I hlen hr hq hqr hCL
  have hvq := qn_vqlt hM hS I hlen hr hq hqr
  -- `Ω_{s′} ≤ B` when `B ≠ 0`
  have hΩB : t2B (ρ.v r) ρ Lc ≠ z → psi (qnS M ρ r L q) z z ≤ t2B (ρ.v r) ρ Lc := by
    intro hB
    cases hBc : t2B (ρ.v r) ρ Lc with
    | z => exact absurd hBc hB
    | psi a b c =>
      have h1 := hBge (psi a b z) (by rw [hBc]; simp [summands])
      have h2 : psi (qnS M ρ r L q) z z ≤ psi a b z :=
        le_trans (le_of_lt (psi_lt_psi_z_iff.mpr (Or.inl hvq))) h1
      refine le_trans h2 ?_
      cases c with
      | z => exact le_refl _
      | psi => exact le_of_lt (T.psi_lt_psi.mpr (Or.inr (Or.inr ⟨rfl, rfl, T.z_lt_psi _ _ _⟩)))
  intro u hu huV g hg
  rcases h u hu huV g hg with h1 | h1 | h1
  · left
    by_cases hB : t2B (ρ.v r) ρ Lc = z
    · rw [hB]; exact h1
    · exact le_trans h1 (le_trans (hΩB hB) (le_of_lt (lt_app_left hB (by simp))))
  · left
    by_cases hB : t2B (ρ.v r) ρ Lc = z
    · rw [hB] at h1 ⊢
      exact le_trans h1 (z_le _)
    · exact le_trans h1 (le_of_lt (lt_app_left hB (by simp)))
  · exact Or.inr h1

end

/-! ## The weak one-frame condition at the seed frame of `N` -/

/-- **One frame, one level of a weak `VSmallRAll`**: `QVRAt` (`V3T2VRA.lean`) with the bound `g ≤ pre` replaced by
`g ≤ pre + Ω_s`. (A candidate for the field; `QVRAt` implies it. Measured with 0 violations at the expansions of the
grafted matrices where `VSmallRAll` fails: `agents/…/qn-dom-f/graft_weak.py`.) -/
def QVRAtW (a : T) (Lv : List T) (cv u : T) : Prop :=
  ∀ s y, cv = psi s y z →
    (lt (spArg a z (sumN Lv)) y = true ∧ lt (psi a z z) (psi s y z) = true) →
    (split y (psi (succ s) z z)).1 ≠ z → ¬ lt a u = true →
    ∀ g ∈ comps u s, g ≤ psi s z z ∨ g ≤ app (spArg a z (sumN Lv)) (psi s z z) ∨ ∃ d ∈ comps u a, g ≤ d

theorem QVRAt.toW {a : T} {Lv : List T} {cv u : T} (h : QVRAt a Lv cv u) : QVRAtW a Lv cv u := by
  intro s y hsy ht hhz hu g hg
  rcases h s y hsy ht hhz hu g hg with h1 | h1 | h1
  · exact Or.inl h1
  · right; left
    by_cases hB : spArg a z (sumN Lv) = z
    · rw [hB] at h1 ⊢; exact le_trans h1 (z_le _)
    · exact le_trans h1 (le_of_lt (lt_app_left hB (by simp)))
  · exact Or.inr (Or.inr h1)

/-- **The weak condition at the seed frame `(r, Lc, q)` of `N = M[n]`** (qn): if `o_N(q)` has the subscript
`s′ = qnS`, then `T2VRAQNDomW` is `QVRAtW` at the levels of `r` in `M`. With `t2VRAQNDomW_holds` this frame needs no
residual. -/
theorem qVRAtW_seed_qn {M : Mat} {ρ : Valn} {r L q : Nat} {Lc : List Nat} {oq Y : T}
    (hoq : oq = psi (qnS M ρ r L q) Y z) (hW : T2VRAQNDomW M ρ r L q Lc) :
    ∀ u, LevAt M ρ r u → QVRAtW (ρ.v r) (Lc.map ρ.o) oq u := by
  intro u hu s y hsy _ _ hu2 g hg
  rw [hoq] at hsy
  injection hsy with hs _ _
  subst hs
  rcases hW u hu hu2 g hg with h1 | h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

/-- **The weak form of the hypothesis `hQNd` of `translation_order_res30`, with no hypothesis**: at every step of
type `t = 2` in the configuration qn, `T2VRAQNDomW` holds. -/
theorem hQNdW_holds :
    T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDomW M ρ r L q Lc) :=
  fun M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL =>
    t2VRAQNDomW_holds C.std C.ne (coreW C.S C.I) hlen hr hq hqr hCL

#print axioms hQNdW_holds
#print axioms qVRAtW_seed_qn
#print axioms t2VRAQNDomW_holds
#print axioms t2SeedQNDomFW_holds
#print axioms t2VRAQNDomW_of

end Ytosk.AQN
