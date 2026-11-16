/-
**The weak `FrameDom` suffices for `prel_tn_dom`** (2026-11-16, repair of the field `fc` of `Inv3V3`).

`FrameDomW a B s X` is `FrameDom a B s X` asked only at the `C` with `app B Ω_s ≤ C` (the weak form measured by agent QN
on the grafted matrices, where `FrameClosed` fails). `prel_tn_domW` is `prel_tn_dom` (V3NodeLhd.lean) with `FrameDomW`:
the range `app B c′ < C < app B Ω_s` is handled without `FrameDom`, since there `C = app B γ` with `c′ < γ ≤ Ω_s`
(`InvW.app_between`) and the components of `c′` are dominated in `comps u γ` by `c′ ◁ ψ_s(y)`.
-/
import Ytosk.V3NodeLhd
import Ytosk.V3InvWTerm2

namespace Ytosk
open T

/-- **`FrameDom` above `B + Ω_s`.** -/
def FrameDomW (a B s X : T) : Prop :=
  ∀ u, ¬ lt a u = true → ∀ C, B < C → psi s z z < C → app B (psi s z z) ≤ C → C ≤ X →
    ∀ g, (g ∈ comps u B ∨ g ∈ comps u s) → ∃ d ∈ C :: (comps u C ++ comps u a), g ≤ d

theorem FrameDom.toW {a B s X : T} (h : FrameDom a B s X) : FrameDomW a B s X :=
  fun u hu C hBC hOC _ hCX g hg => h u hu C hBC hOC hCX g hg

/-- **`prel_tn_dom` with the weak `FrameDom`.** -/
theorem prel_tn_domW {a B s' y' s y : T} (hc : isOT (psi s y z) = true)
    (hl : Lhd z (psi s' y' z) (psi s y z))
    (hn' : ¬ (lt B y' = true ∧ lt (psi a z z) (psi s' y' z) = true))
    (ht : lt B y = true ∧ lt (psi a z z) (psi s y z) = true)
    (hB : ∀ q ∈ summands B, psi s y z ≤ q) (hdom : FrameDomW a B s (H s y))
    (hss : y' ≠ z → s' = s) :
    PRelA a (app B (psi s' y' z)) (H s y) := by
  have has := le_of_trig ht.2
  have hyz : y ≠ z := ne_z_of_lt ht.1
  have hcB : psi s' y' z ≤ app B (psi s' y' z) :=
    le_app_psi (fun q hq => le_trans (le_of_lt hl.1) (hB q hq))
  have hOc : psi s z z ≤ psi s y z := psi_le_psi_arg (z_le _)
  refine ⟨le_tn hc hl.1 ht hB, fun u hu C h1 h2 g hg => ?_⟩
  by_cases hCw : app B (psi s z z) ≤ C
  swap
  · -- the range below `B + Ω_s`: `C = app B γ` with `c′ < γ ≤ Ω_s`
    have hz0 : g ≤ z → ∃ d ∈ C :: (comps u C ++ comps u a), g ≤ d :=
      fun h => ⟨C, List.mem_cons_self .., le_trans h (z_le _)⟩
    obtain ⟨γ, hxγ, hγw, hcomps⟩ := InvW.comps_of_between h1 (le_of_lt (lt_of_not_ge hCw)) u
    rw [comps_app] at hg
    rcases List.mem_append.mp hg with hg | hg
    · exact ⟨g, List.mem_cons_of_mem _ (by rw [hcomps]; exact List.mem_append_left _ (List.mem_append_left _ hg)), le_refl _⟩
    · obtain ⟨w, hw, hgw⟩ := hl.2 u γ hxγ (le_trans hγw hOc) g hg
      rcases List.mem_append.mp hw with hw | hw
      · exact ⟨w, List.mem_cons_of_mem _ (by rw [hcomps]; exact List.mem_append_left _ (List.mem_append_right _ hw)), hgw⟩
      · simp only [Gc, comps, List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw; exact hz0 hgw
  have hBC : B < C := lt_of_le_of_lt (le_app_self _ _) h1
  have hcC : psi s' y' z < C := lt_of_le_of_lt hcB h1
  have hd : ∀ w, (w ∈ comps u B ∨ w ∈ comps u s) → psi s z z < C → g ≤ w →
      ∃ d ∈ C :: (comps u C ++ comps u a), g ≤ d := by
    intro w hw hOC hgw
    obtain ⟨d, hd, hwd⟩ := hdom u hu C hBC hOC hCw h2 w hw
    exact ⟨d, hd, le_trans hgw hwd⟩
  have hz : g ≤ z → ∃ d ∈ C :: (comps u C ++ comps u a), g ≤ d :=
    fun h => ⟨C, List.mem_cons_self .., le_trans h (z_le _)⟩
  rw [comps_app] at hg
  rcases List.mem_append.mp hg with hg | hg
  · have hBz : B ≠ z := by rintro rfl; simp [comps] at hg
    exact hd g (Or.inl hg) (lt_trans (om_lt_B hBz hyz hB) hBC) (le_refl _)
  -- a component of `c'`
  by_cases hCc : C ≤ psi s y z
  · obtain ⟨w, hw, hgw⟩ := hl.2 u C hcC hCc g hg
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, List.mem_cons_of_mem _ (List.mem_append_left _ hw), hgw⟩
    · simp only [Gc, comps, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; exact hz hgw
  have hcC' : psi s y z < C := lt_of_not_ge hCc
  have hOC : psi s z z < C := lt_of_le_of_lt hOc hcC'
  have hsu : ¬ s < u := not_lt_of_le_lev has hu
  by_cases hy' : y' = z
  · subst hy'
    rcases (le_iff _ _).mp (le_of_lt hl.1) with hlt | heq
    · rcases psi_lt_psi_z_iff.mp hlt with hss' | ⟨rfl, _⟩
      · -- `s' < s`: through `Ω_s`
        have hlt' : psi s' z z < psi s z z := psi_lt_psi_z_iff.mpr (Or.inl hss')
        obtain ⟨w, hw, hgw⟩ := hl.2 u (psi s z z) hlt' hOc g hg
        rw [List.mem_append, comps_psi_z_of_ge hsu] at hw
        simp only [Gc, comps, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
        rcases hw with (rfl | hw | hw) | rfl
        · exact hz hgw
        · simp at hw
        · exact hd w (Or.inr hw) hOC hgw
        · exact hz hgw
      · rw [comps_psi_z_of_ge hsu] at hg
        simp only [List.mem_cons, List.mem_append] at hg
        rcases hg with rfl | hg | hg
        · exact hz (le_refl _)
        · simp [comps] at hg
        · exact hd g (Or.inr hg) hOC (le_refl _)
    · exact absurd heq (ne_of_lt hl.1)
  · obtain rfl := hss hy'
    rw [comps_psi_z_of_ge hsu] at hg
    simp only [List.mem_cons, List.mem_append] at hg
    have htr : lt (psi a z z) (psi s' y' z) = true := by
      show psi a z z < psi s' y' z
      rcases (le_iff _ _).mp has with h | rfl
      · exact psi_lt_psi_z_iff.mpr (Or.inl h)
      · exact psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, lt_of_le_of_ne (z_le _) (Ne.symm hy')⟩)
    have hyB : y' ≤ B := not_lt.mp (fun h => hn' ⟨h, htr⟩)
    rcases hg with rfl | hgy | hgs
    · exact ⟨C, List.mem_cons_self .., le_trans hyB (le_of_lt hBC)⟩
    · rcases (le_iff _ _).mp hyB with hyB | hyB
      · have h1' : psi s' y' z < psi s' B z := psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, hyB⟩)
        have h2' : psi s' B z ≤ psi s' y z := psi_le_psi_arg (le_of_lt ht.1)
        have hgc : g ∈ comps u (psi s' y' z) := by rw [comps_psi_z_of_ge hsu]; simp [hgy]
        obtain ⟨w, hw, hgw⟩ := hl.2 u _ h1' h2' g hgc
        rw [List.mem_append, comps_psi_z_of_ge hsu] at hw
        simp only [Gc, comps, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
        rcases hw with (rfl | hw | hw) | rfl
        · exact ⟨C, List.mem_cons_self .., le_trans hgw (le_of_lt hBC)⟩
        · exact hd w (Or.inl hw) hOC hgw
        · exact hd w (Or.inr hw) hOC hgw
        · exact hz hgw
      · rw [hyB] at hgy; exact hd g (Or.inl hgy) hOC (le_refl _)
    · exact hd g (Or.inr hgs) hOC (le_refl _)

end Ytosk

#print axioms Ytosk.FrameDom.toW
#print axioms Ytosk.prel_tn_domW
