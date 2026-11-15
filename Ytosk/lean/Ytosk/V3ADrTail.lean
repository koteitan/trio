/-
drop-keeps-inv / hard-gap: the residual of the input `hard` as a statement about two places of the new state.

In a hard frame the new state `y′` and the old state `y` are `y′ = P + ψ_{e′}(b′) + R′` and `y = P + ψ_e(b) + R` with
`ψ_{e′}(b′) < ψ_e(b)` (the first difference of the lists of summands, `first_diff`), or `y′ = P` is a prefix of `y`.
The summand of `y` at the first difference is in the high part (`s < e`), because the high part of `y′` is below the
high part of `y`. The components of `P` are covered by `hard_prefix`, and those of the summand `ψ_{e′}(b′)` by
`hard_first` when `s < e′` and `ψ_{e′}(b′) ⊴ ψ_e(b)`. When the components of the summand `ψ_{e′}(b′)` are bounded,
a component of `R′` is bounded unless it lies above `y′` and at most at `P + ψ_{e′}(b′ + 1)` (`hard_tail`).
So the input `hard` follows from the bound `g ≤ H s y′` for
- the components of `R′` (the summands of `y′` after the first difference) in the interval from `y′` (excluded) to
  `P + ψ_{e′}(b′ + 1)`, and
- the components of the summand `ψ_{e′}(b′)` when `e′ ≤ s`, or when it is not `⊴` the summand `ψ_e(b)`; of these
  only the ones above `y′`, and, when `e′ < e`, only the ones at most `P + Ω_{e′+1}` or at most a component of `e′`
  (`hard_sub`)
(`HardTailI`, `hardArgI_of_tail`). This residual follows from the input `hard` (`HardArgI.toTail`), and it implies
the gap residual `HHardGap` (`hHardGap_of_tail`).
-/
import Ytosk.V3ADrDrop

namespace Ytosk.ADr
open T Ytosk Ytosk.V3Main Ytosk.WfExQ1

/-- The first difference of two terms as lists of summands: `y′` is a prefix of `y`, or the two have a common prefix
`P` followed by summands `ψ_{e′}(b′) < ψ_e(b)`. -/
theorem first_diff : ∀ {y' y : T}, y' < y →
    (∃ P e b R, y' = P ∧ y = app P (psi e b R)) ∨
    (∃ P e' b' R' e b R, y' = app P (psi e' b' R') ∧ y = app P (psi e b R) ∧ psi e' b' z < psi e b z)
  | z, z, h => absurd h (lt_irrefl _)
  | z, psi e b R, _ => Or.inl ⟨z, e, b, R, rfl, rfl⟩
  | psi _ _ _, z, h => absurd h (T.not_lt_z _)
  | psi a b c, psi a' b' c', h => by
    rcases psi_lt_psi.mp h with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr ⟨z, a, b, c, a', b', c', rfl, rfl, psi_lt_psi.mpr (Or.inl h1)⟩
    · exact Or.inr ⟨z, a, b, c, a', b', c', rfl, rfl, psi_lt_psi.mpr (Or.inr (Or.inl ⟨h1, h2⟩))⟩
    · rcases first_diff h3 with ⟨P, e, b0, R, hP, hy⟩ | ⟨P, e', b'', R', e, b0, R, hy', hy, hlt⟩
      · exact Or.inl ⟨psi a b P, e, b0, R, by rw [hP], by rw [hy, ← h1, ← h2]; rfl⟩
      · exact Or.inr ⟨psi a b P, e', b'', R', e, b0, R, by rw [hy']; rfl, by rw [hy, ← h1, ← h2]; rfl, hlt⟩

/-- The high part of `P + Q` is the high part of `P` when `Q` starts in the low part. -/
theorem split_app_low {θ : T} : ∀ (P : T) {Q : T}, (Q = z ∨ head Q < θ) →
    (split (app P Q) θ).1 = (split P θ).1
  | z, Q, h => by
    rw [show app z Q = Q from rfl, split_low h]; rfl
  | psi a b c, Q, h => by
    simp only [app, split]
    by_cases hlt : lt (psi a b z) θ = true
    · rw [if_pos hlt, if_pos hlt]
    · rw [if_neg hlt, if_neg hlt]
      simp only
      rw [split_app_low c h]

/-- The high part of `P` is at most the high part of `P + Q`. -/
theorem split_fst_le_app {θ : T} : ∀ (P Q : T), (split P θ).1 ≤ (split (app P Q) θ).1
  | z, _ => z_le _
  | psi a b c, Q => by
    simp only [app, split]
    by_cases hlt : lt (psi a b z) θ = true
    · rw [if_pos hlt, if_pos hlt]
    · rw [if_neg hlt, if_neg hlt]
      simp only
      rcases (le_iff _ _).mp (split_fst_le_app c Q) with h | h
      · exact le_of_lt (psi_lt_psi.mpr (Or.inr (Or.inr ⟨rfl, rfl, h⟩)))
      · rw [h]

theorem comps_psi_tail (a e b R : T) : comps a (psi e b R) = comps a (psi e b z) ++ comps a R := by
  simp [comps]

theorem mem_comps_psi_z {a e b g : T} (hae : ¬ lt e a = true) :
    g ∈ comps a (psi e b z) ↔ g = b ∨ g ∈ comps a b ∨ g ∈ comps a e := by
  simp [comps, hae]

theorem mem_comps_one {a d : T} (h : d ∈ comps a one) : d = z := by
  by_cases hz : lt z a = true
  · simp [one, comps, hz] at h
  · simpa [one, comps, hz] using h

theorem size_le_H {s y : T} (hc : isOT (psi s y z) = true) : size y ≤ size (H s y) := by
  rw [H_eq hc]
  by_cases hlo : (split y (psi (succ s) z z)).2 = z
  · have e := split_app (psi (succ s) z z) y
    rw [hlo, app_z_right] at e
    exact le_of_eq (by rw [if_pos hlo, app_z_right, e])
  · rw [if_neg hlo, size_app]; simp only [size]; omega

/-- **The components after the first difference.** Let the two states be `y′ = P + ψ_{e′}(b′) + R′` and
`y = P + ψ_e(b) + R` with `ψ_{e′}(b′) < ψ_e(b)` and `s < e`, under the hypotheses of `hard_main`, and let every
component of the summand `ψ_{e′}(b′)` at the level `a` be at most `H s y′`. Then a component `g` of `R′` at the level
`a` is at most `H s y′`, or it lies above `y′` and at most at `P + ψ_{e′}(b′ + 1)`. (The definition of `◁` at
`c = ψ_s(P + ψ_{e′}(b′ + 1))`: `g` is at most `P + ψ_{e′}(b′ + 1)`, or at most a component of `P` (`hard_prefix`),
or at most `b′ + 1`, a component of `b′`, a component of `e′`, or a component of `s`.) -/
theorem hard_tail {a s y' y B P R' b' b R e' e : T}
    (hc' : isOT (psi s y' z) = true) (hc : isOT (psi s y z) = true)
    (has : ¬ lt s a = true) (hse : s < e)
    (hl : Lhd z (psi s y' z) (psi s y z)) (hBy : B < y')
    (hfr : ∀ d ∈ comps a s, d ≤ psi s z z ∨ d ≤ B)
    (hold : isOT (psi a (H s y) z) = true)
    (hy' : y' = app P (psi e' b' R')) (hy : y = app P (psi e b R))
    (hlt : psi e' b' z < psi e b z)
    (hX : ∀ g ∈ comps a (psi e' b' z), g ≤ H s y') :
    ∀ g ∈ comps a R', g ≤ H s y' ∨ (y' < g ∧ g ≤ app P (psi e' (succ b') z)) := by
  intro g hg
  by_cases hbad : g ≤ H s y'
  · exact Or.inl hbad
  have hy0 : y' ≠ z := by rintro rfl; exact T.not_lt_z _ hBy
  -- `ψ_s(y′) ≤ H s y′`
  have hpH : psi s y' z ≤ H s y' := by
    have hHne : H s y' ≠ z := by
      intro h0
      have := le_H hc'
      rw [h0] at this
      exact hy0 (le_antisymm this (z_le _))
    exact le_trans (H_summands_ge hc' _ (head_mem_summands hHne)) (head_le_self _)
  have hΩs : psi s z z ≤ psi s y' z := by
    rcases (le_iff _ _).mp (z_le y') with h0 | h0
    · exact le_of_lt (psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, h0⟩)))
    · rw [← h0]
  have hgy : g ∈ comps a y' := by
    rw [hy', comps_app, comps_psi_tail]
    exact List.mem_append_right _ (List.mem_append_right _ hg)
  have hgc : g ∈ comps a (psi s y' z) := by
    simp only [comps, if_neg has, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inr (Or.inl hgy))
  -- the term `c = ψ_s(P + ψ_{e′}(b′ + 1))` lies above `ψ_s(y′)` and at most at `ψ_s(y)`
  have h1 : psi e' b' R' < psi e' (succ b') z := psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, lt_succ_self b'⟩))
  have h2 : psi e' (succ b') z ≤ psi e b R := by
    rcases psi_lt_psi.mp hlt with h | ⟨h, hb⟩ | ⟨_, _, h⟩
    · exact le_of_lt (psi_lt_psi.mpr (Or.inl h))
    · rw [h]
      rcases (le_iff _ _).mp (succ_le_of_lt hb) with h3 | h3
      · exact le_of_lt (psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, h3⟩)))
      · rw [h3]
        rcases (le_iff _ _).mp (z_le R) with h4 | h4
        · exact le_of_lt (psi_lt_psi.mpr (Or.inr (Or.inr ⟨rfl, rfl, h4⟩)))
        · rw [← h4]
    · exact absurd h (lt_irrefl _)
  have hlo : psi s y' z < psi s (app P (psi e' (succ b') z)) z := by
    refine psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, ?_⟩))
    rw [hy']; exact (app_lt_app_left_iff P).mpr h1
  have hhi : psi s (app P (psi e' (succ b') z)) z ≤ psi s y z := by
    rw [hy]
    rcases (le_iff _ _).mp h2 with h | h
    · exact le_of_lt (psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, (app_lt_app_left_iff P).mpr h⟩)))
    · rw [h]
  obtain ⟨d, hd, hgd⟩ := hl.2 a _ hlo hhi g hgc
  simp only [Gc, comps, if_neg has, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with (hd | hd | hd) | hd
  · subst hd
    exact Or.inr ⟨lt_of_le_of_lt (le_H hc') (not_le.mp hbad), hgd⟩
  · exfalso
    rw [comps_app] at hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hbad (le_trans hgd (hard_prefix hc' hc has hse hl hBy hfr hold hy' hy d hd))
    · by_cases hae : lt e' a = true
      · simp [comps, hae] at hd
      · have hb' : b' ≤ H s y' := hX b' ((mem_comps_psi_z hae).mpr (Or.inl rfl))
        rcases (mem_comps_psi_z hae).mp hd with hd | hd | hd
        · have hne : b' ≠ H s y' := by
            intro h
            have h3 := size_le_H hc'
            rw [← h, hy', size_app] at h3
            simp only [size] at h3
            omega
          rw [hd] at hgd
          exact hbad (le_trans hgd (succ_le_of_lt (lt_of_le_of_ne hb' hne)))
        · rw [succ, comps_app] at hd
          rcases List.mem_append.mp hd with hd | hd
          · exact hbad (le_trans hgd (hX d ((mem_comps_psi_z hae).mpr (Or.inr (Or.inl hd)))))
          · rw [mem_comps_one hd] at hgd
            exact hbad (le_trans hgd (z_le _))
        · exact hbad (le_trans hgd (hX d ((mem_comps_psi_z hae).mpr (Or.inr (Or.inr hd)))))
  · exfalso
    rcases hfr d hd with h | h
    · exact hbad (le_trans hgd (le_trans h (le_trans hΩs hpH)))
    · exact hbad (le_trans (le_trans hgd h) (le_trans (le_of_lt hBy) (le_H hc')))
  · subst hd; exact absurd (le_trans hgd (z_le _)) hbad

/-- **The components of `y′` when the subscript at the first difference grows.** Let the two states be
`y′ = P + ψ_{e′}(b′) + R′` and `y = P + ψ_e(b) + R` with `e′ < e` and `s < e`, under the hypotheses of `hard_main`.
Then a component `g` of `y′` at the level `a` is at most `H s y′`, or at most `P + Ω_{e′+1}`, or at most a component
of `e′` at the level `a`. (The definition of `◁` at `c = ψ_s(P + Ω_{e′+1})`.) -/
theorem hard_sub {a s y' y B P R' b' b R e' e : T}
    (hc' : isOT (psi s y' z) = true) (hc : isOT (psi s y z) = true)
    (has : ¬ lt s a = true) (hse : s < e)
    (hl : Lhd z (psi s y' z) (psi s y z)) (hBy : B < y')
    (hfr : ∀ d ∈ comps a s, d ≤ psi s z z ∨ d ≤ B)
    (hold : isOT (psi a (H s y) z) = true)
    (hy' : y' = app P (psi e' b' R')) (hy : y = app P (psi e b R)) (hee : e' < e) :
    ∀ g ∈ comps a y', g ≤ H s y' ∨ g ≤ app P (psi (succ e') z z) ∨ ∃ d ∈ comps a e', g ≤ d := by
  intro g hgy
  by_cases hbad : g ≤ H s y'
  · exact Or.inl hbad
  have hy0 : y' ≠ z := by rintro rfl; exact T.not_lt_z _ hBy
  -- `ψ_s(y′) ≤ H s y′`
  have hpH : psi s y' z ≤ H s y' := by
    have hHne : H s y' ≠ z := by
      intro h0
      have := le_H hc'
      rw [h0] at this
      exact hy0 (le_antisymm this (z_le _))
    exact le_trans (H_summands_ge hc' _ (head_mem_summands hHne)) (head_le_self _)
  have hΩs : psi s z z ≤ psi s y' z := by
    rcases (le_iff _ _).mp (z_le y') with h0 | h0
    · exact le_of_lt (psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, h0⟩)))
    · rw [← h0]
  have hgc : g ∈ comps a (psi s y' z) := by
    simp only [comps, if_neg has, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inr (Or.inl hgy))
  have h1 : psi e' b' R' < psi (succ e') z z := psi_lt_psi.mpr (Or.inl (lt_succ_self e'))
  have h2 : psi (succ e') z z ≤ psi e b R := by
    rcases (le_iff _ _).mp (succ_le_of_lt hee) with h3 | h3
    · exact le_of_lt (psi_lt_psi.mpr (Or.inl h3))
    · rw [h3]
      rcases (le_iff _ _).mp (z_le b) with h4 | h4
      · exact le_of_lt (psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, h4⟩)))
      · rw [← h4]
        rcases (le_iff _ _).mp (z_le R) with h5 | h5
        · exact le_of_lt (psi_lt_psi.mpr (Or.inr (Or.inr ⟨rfl, rfl, h5⟩)))
        · rw [← h5]
  have hlo : psi s y' z < psi s (app P (psi (succ e') z z)) z := by
    refine psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, ?_⟩))
    rw [hy']; exact (app_lt_app_left_iff P).mpr h1
  have hhi : psi s (app P (psi (succ e') z z)) z ≤ psi s y z := by
    rw [hy]
    rcases (le_iff _ _).mp h2 with h | h
    · exact le_of_lt (psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, (app_lt_app_left_iff P).mpr h⟩)))
    · rw [h]
  obtain ⟨d, hd, hgd⟩ := hl.2 a _ hlo hhi g hgc
  simp only [Gc, comps, if_neg has, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with (hd | hd | hd) | hd
  · subst hd
    exact Or.inr (Or.inl hgd)
  · rw [comps_app] at hd
    rcases List.mem_append.mp hd with hd | hd
    · exact absurd (le_trans hgd (hard_prefix hc' hc has hse hl hBy hfr hold hy' hy d hd)) hbad
    · by_cases hae : lt (succ e') a = true
      · simp [comps, hae] at hd
      · rcases (mem_comps_psi_z hae).mp hd with hd | hd | hd
        · rw [hd] at hgd; exact absurd (le_trans hgd (z_le _)) hbad
        · simp [comps] at hd
        · rw [succ, comps_app] at hd
          rcases List.mem_append.mp hd with hd | hd
          · exact Or.inr (Or.inr ⟨d, hd, hgd⟩)
          · rw [mem_comps_one hd] at hgd
            exact absurd (le_trans hgd (z_le _)) hbad
  · exfalso
    rcases hfr d hd with h | h
    · exact hbad (le_trans hgd (le_trans h (le_trans hΩs hpH)))
    · exact hbad (le_trans (le_trans hgd h) (le_trans (le_of_lt hBy) (le_H hc')))
  · subst hd; exact absurd (le_trans hgd (z_le _)) hbad

/-- **The tail form of `HardArgI`**: the conclusion only for the components of the summands of `y′` after the first
difference with `y` that lie above `y′` and at most at `P + ψ_{e′}(b′ + 1)` (the others are covered by `hard_tail`),
and for the components of the first differing summand `ψ_{e′}(b′)` of `y′` when it is not in the high part
(`e′ ≤ s`) or not `⊴` the summand `ψ_e(b)` of `y` at the same place; of these only the ones above `y′`, and, when
`e′ < e`, only the ones at most `P + Ω_{e′+1}` or at most a component of `e′` (the others are covered by `hard_sub`). -/
def HardTailI (M : Mat) (x : Nat) (ρ ρ' : Valn) (rk : Bool → Nat → Nat) : Prop :=
  ∀ i, i < x → ∀ (Lc : List Nat) (cs : Nat), CL (M.take x) i = Lc ++ [cs] →
    ρ'.v i = ρ.v i → PO ρ ρ' cs → PV2 M ρ ρ' cs →
    (∀ c, c < x → rk true c < rk true i → PO ρ ρ' c ∧ PV2 M ρ ρ' c) → ∀ s y' y,
    ρ'.o cs = psi s y' z → ρ.o cs = psi s y z → lt (ρ.v i) s = true →
    (lt (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) y' = true ∧ lt (psi (ρ.v i) z z) (psi s y' z) = true) →
    (lt (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) y = true ∧ lt (psi (ρ.v i) z z) (psi s y z) = true) →
    (split y' (psi (succ s) z z)).1 < (split y (psi (succ s) z z)).1 →
    ∀ P R' b' b R e' e, y' = app P (psi e' b' R') → y = app P (psi e b R) → psi e' b' z < psi e b z →
      (∀ g ∈ comps (ρ.v i) R', y' < g → g ≤ app P (psi e' (succ b') z) → g ≤ H s y') ∧
      ((s < e' → ¬ LhdE (psi e' b' z) (psi e b z)) → ∀ g ∈ comps (ρ.v i) (psi e' b' z), y' < g →
        (e' < e → g ≤ app P (psi (succ e') z z) ∨ ∃ d ∈ comps (ρ.v i) e', g ≤ d) → g ≤ H s y')

theorem HardArgI.toTail {M : Mat} {x : Nat} {ρ ρ' : Valn} {rk : Bool → Nat → Nat} (h : HardArgI M x ρ ρ' rk) :
    HardTailI M x ρ ρ' rk := by
  intro i hi Lc cs hcl hv hPO hPV hlow s y' y hs' hs has ht' ht hhi P R' b' b R e' e hy' _ _
  have hall := h i hi Lc cs hcl hv hPO hPV hlow s y' y hs' hs has ht' ht hhi
  refine ⟨fun g hg _ _ => hall g ?_, fun _ g hg _ _ => hall g ?_⟩
  · rw [hy', comps_app, comps_psi_tail]
    exact List.mem_append_right _ (List.mem_append_right _ hg)
  · rw [hy', comps_app, comps_psi_tail]
    exact List.mem_append_right _ (List.mem_append_left _ hg)

section
variable {M : Mat} {x : Nat} (hx : x + 1 = M.length)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M)
  {ρ ρ' : Valn} {rk : Bool → Nat → Nat}
  (hC : Cons M ρ) (hG : Good3 M ρ) (hVS : VSmallF M ρ) (hFO : FrameOT M ρ)
include hx hR0 hZ2 hSD hZ1 hUAT hC hG hVS hFO

/-- `HardArgI` from its tail form (`first_diff`, `hard_prefix`, `hard_first`). -/
theorem hardArgI_of_tail (h : HardTailI M x ρ ρ' rk) : HardArgI M x ρ ρ' rk := by
  intro i hi Lc cs hcl hv hPO hPV hlow s y' y hs' hs has ht' ht hhi
  have hiM : i < M.length := by omega
  have hc' : isOT (psi s y' z) = true := by rw [← hs']; exact hPO.2.1
  have hy0 : y' ≠ z := ne_z_of_lt ht'.1
  have hl : Lhd z (psi s y' z) (psi s y z) := by
    rcases hPO.1 with hE | ⟨⟨w', w, X, e1, _, _⟩, _⟩
    · rw [hs', hs] at hE
      rcases hE with hE | hE
      · simp only [psi.injEq] at hE
        rw [hE.2.1] at hhi
        exact absurd hhi (lt_irrefl _)
      · exact hE
    · rw [hs'] at e1
      simp only [psi.injEq] at e1
      exact absurd e1.2.1 hy0
  have has' : ¬ lt s (ρ.v i) = true := fun h' =>
    lt_irrefl _ (lt_trans (show ρ.v i < s from has) (show s < ρ.v i from h'))
  obtain ⟨Tl, hTl⟩ := cl_prefix hx hR0 hZ2 hSD hZ1 hUAT hi
  have hclM : CL M i = Lc ++ [cs] ++ Tl := by rw [hTl, hcl]
  have hcsM : cs < M.length := by
    have := (mem_children (cl_mem_children (show cs ∈ CL M i by rw [hclM]; simp))).2; omega
  have hvM : s = ρ.v cs := by
    obtain ⟨y0, hy0⟩ := o_psi_sub hC hcsM
    rw [hs] at hy0; simp only [psi.injEq] at hy0
    rw [hy0.1, sf_ot (hG.ot_v cs hcsM)]
  have hfr := hVS i hiM Lc cs Tl (by rw [hclM]; simp)
  have hc : isOT (psi s y z) = true := by rw [← hs]; exact hG.ot_o cs hcsM
  -- the old value of the frame is standard
  obtain ⟨hsM, hpM⟩ := cl_vals hC hG hiM
  rw [hclM] at hsM hpM
  simp only [List.map_append, List.map_cons, List.map_nil] at hsM hpM
  have hp1 := List.pairwise_append.mp hpM
  have hsLc : ∀ t ∈ Lc.map ρ.o ++ [ρ.o cs], Single t := fun t ht => hsM t (by
    rcases List.mem_append.mp ht with h | h
    · simp only [List.mem_append, List.mem_cons]; exact Or.inl (Or.inl h)
    · simp at h; rw [h]; simp)
  have hpLc : (Lc.map ρ.o ++ [ρ.o cs]).Pairwise (fun a b => b ≤ a) := hp1.1
  have hstate : spArg (ρ.v i) z (sumN ((Lc ++ [cs]).map ρ.o)) =
      step (ρ.v i) (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) s y z := by
    rw [List.map_append, List.map_singleton, sumN_append_dec hsLc hpLc,
      sumN_singleton (single_o hC hG hcsM), spArg_app, hs, spArg_single]
  have hot : isOT (psi (ρ.v i) (step (ρ.v i) (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) s y z) z) = true := by
    rw [← hstate]
    cases Tl with
    | nil =>
      have ho := o_spArg hC hG hiM
      rw [cvals_eq_map hC hG i, hclM] at ho
      simp only [List.append_nil] at ho
      rw [← ho]; exact hG.ot_o i hiM
    | cons c0 Tl' => exact hFO i hiM (Lc ++ [cs]) c0 Tl' (by rw [hclM])
  have hst : step (ρ.v i) (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) s y z = H s y := by
    unfold step; rw [if_pos ht]
  rw [hst] at hot
  have hfr' : ∀ d ∈ comps (ρ.v i) s, d ≤ psi s z z ∨ d ≤ spArg (ρ.v i) z (sumN (Lc.map ρ.o)) := by
    rw [hvM]; exact hfr
  have hyy : y' < y := by
    rcases psi_lt_psi.mp hl.1 with h1 | ⟨_, h1⟩ | ⟨_, _, h1⟩
    · exact absurd h1 (lt_irrefl _)
    · exact h1
    · exact absurd h1 (T.not_lt_z _)
  -- the summand of `y` at the first difference is in the high part
  have hhigh : ∀ P Q' e b R, y' = app P Q' → y = app P (psi e b R) → s < e := by
    intro P Q' e b R hy' hy
    by_contra hse
    have hlw : head (psi e b R) < psi (succ s) z z := by
      show psi e b z < psi (succ s) z z
      rw [psi_lt_psi_z_iff]; exact Or.inl (lt_succ_iff.mpr (not_lt.mp hse))
    have e1 : (split y (psi (succ s) z z)).1 = (split P (psi (succ s) z z)).1 := by
      rw [hy]; exact split_app_low P (Or.inr hlw)
    have e2 : (split P (psi (succ s) z z)).1 ≤ (split y' (psi (succ s) z z)).1 := by
      rw [hy']; exact split_fst_le_app P Q'
    rw [e1] at hhi
    exact absurd hhi (not_lt.mpr e2)
  intro g hg
  rcases first_diff hyy with ⟨P, e, b, R, hP, hy⟩ | ⟨P, e', b', R', e, b, R, hy', hy, hlt⟩
  · have hy' : y' = app P z := by rw [app_z_right]; exact hP
    exact hard_prefix hc' hc has' (hhigh P z e b R hy' hy) hl ht'.1 hfr' hot hy' hy g (by rw [← hP]; exact hg)
  · have hse := hhigh P (psi e' b' R') e b R hy' hy
    have hT := h i hi Lc cs hcl hv hPO hPV hlow s y' y hs' hs has ht' ht hhi P R' b' b R e' e hy' hy hlt
    have hX1 : ∀ g ∈ comps (ρ.v i) (psi e' b' z), g ≤ H s y' := by
      intro g hg
      by_cases hX : s < e' ∧ LhdE (psi e' b' z) (psi e b z)
      · exact hard_first hc' hc has' hX.1 hl ht'.1 hfr' hot hy' hy hX.2 g hg
      · by_contra hbad
        have hgy : g ∈ comps (ρ.v i) y' := by
          rw [hy', comps_app, comps_psi_tail]
          exact List.mem_append_right _ (List.mem_append_left _ hg)
        exact hbad (hT.2 (fun h1 h2 => hX ⟨h1, h2⟩) g hg (lt_of_le_of_lt (le_H hc') (not_le.mp hbad))
          (fun hee => (hard_sub hc' hc has' hse hl ht'.1 hfr' hot hy' hy hee g hgy).resolve_left hbad))
    rw [hy', comps_app, comps_psi_tail] at hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hard_prefix hc' hc has' hse hl ht'.1 hfr' hot hy' hy g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hX1 g hg
    · rcases hard_tail hc' hc has' hse hl ht'.1 hfr' hot hy' hy hlt hX1 g hg with h3 | ⟨h3, h4⟩
      · exact h3
      · exact hT.1 g hg h3 h4

end

/-- Residual `hard`, tail form: the bound for the components of `y′` after the first difference with `y`, and for the
first differing summand when it is low or not `⊴` the old summand. -/
def HHardTail : Prop :=
  ∀ M ρ rk, Std M → M ≠ SRO → 2 ≤ M.length → Inv3V3 M ρ rk →
    HardTailI M (M.length - 1) ρ (drop1 M (M.length - 1) rk) rk

/-- The gap residual follows from the tail residual. -/
theorem hHardGap_of_tail (h : HHardTail) : HHardGap :=
  fun M ρ rk hM hS hl I =>
    have S := sInv_std hM hS
    have hx : M.length - 1 + 1 = M.length := by omega
    (hardArgI_of_tail hx S.r0p S.z2 S.sibDec S.z1c S.uat I.cons I.good I.vs I.fo (h M ρ rk hM hS hl I)).toGap

/-- The tail residual follows from `HDropInputsV3` (it is not stronger than the original input `hard`). -/
theorem hHardTail_of_hDropInputsV3 (h : HDropInputsV3) : HHardTail :=
  fun M ρ rk hM hS hl I => (HardArg.toI (h M ρ rk hM hS hl I).hard rk).toTail

/-- **`HDropInputsV3` from the tail residual of `hard` and the residuals of `ws`, `ab`, `ua`.** -/
theorem hDropInputsV3_of_tail (hH : HHardTail) (hW : HBumpWeakSrc) (hA : HBumpAbs) (hU : HUpgAbsC) :
    HDropInputsV3 :=
  hDropInputsV3_of_parts (hHardGap_of_tail hH) hW hA hU

#print axioms first_diff
#print axioms hard_tail
#print axioms hard_sub
#print axioms hardArgI_of_tail
#print axioms hHardGap_of_tail
#print axioms hHardTail_of_hDropInputsV3
#print axioms hDropInputsV3_of_tail

end Ytosk.ADr
