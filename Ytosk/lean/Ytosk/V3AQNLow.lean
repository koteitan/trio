/-
**qn (t = 2): the low cuts, narrowed to the components that are visible at no level of `r` (agent QN, 2026-11-15).**

`QNLowF` (`V3AQNPath`) asks the bound of `T2SeedQNDomF` at the cuts `u` that are not at or above a level of `r`, for the
components `g` of `s′` with `g ≰ Ω_{v(q)}`. If such a `g` is also a component of `s′` at a level `u_0` of `r`
(`u < u_0 ≤ V`), then `T2VRAQNDom` at `u_0` gives `g ≤ Ω_{s′}` (excluded: `Ω_{s′} < Ω_{v(q)}`), `g ≤ B`, or `g ≤ d` for a
component `d` of `V` at `u_0`, which is a component of `V` at `u` as well. So only the components that are visible at
no level of `r` remain: `QNLowF2`.

`QNLowF2` is false in general: it fails at the standard matrix `CexF.M` of `V3AQNCexQN.lean` (measured,
`agents/…/qn-dom-f/graft3.py`; `CexF.not_t2SeedQNDomF`).
-/
import Ytosk.V3AQNCorner

namespace Ytosk.AQN
open T Classical V3Main V3Main.SeedPF WfExQ1 WfExQ2

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **Residual (qn, the cuts not at or above a level of `r`)**: `T2SeedQNDomF` at the cuts `u ≤ V` that are not at or
above any level of `r`, for the components of `s′` that are not below `Ω_{v(q)}` and are not components of `s′` at any
level of `r`. -/
def QNLowF2 (M : Mat) (ρ : Valn) (r L q : Nat) (Lc : List Nat) : Prop :=
  Lc ≠ [] → ∀ u, ¬ lt (ρ.v r) u = true → (∀ u0, LevAt M ρ r u0 → ¬ u0 ≤ u) →
    ∀ g ∈ comps u (qnS M ρ r L q), ¬ g ≤ psi (ρ.v q) z z →
      (∀ u0, LevAt M ρ r u0 → ¬ lt (ρ.v r) u0 = true → g ∉ comps u0 (qnS M ρ r L q)) →
      g ≤ t2B (ρ.v r) ρ Lc ∨ (∃ d ∈ comps u (t2B (ρ.v r) ρ Lc), g ≤ d) ∨ ∃ d ∈ comps u (ρ.v r), g ≤ d

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
  {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
  (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {Lc : List Nat} (hCL : CL M r = Lc ++ [q])
include hM hS I hlen hr hq hqr hCL

/-- **`QNLowF` from `QNLowF2` and `T2VRAQNDom`.** -/
theorem qnLowF_of2 (hV : T2VRAQNDom M ρ r L q Lc) (h : QNLowF2 M ρ r L q Lc) : QNLowF M ρ r L q Lc := by
  intro hLc u huV hno g hg hgq
  by_cases hvis : ∃ u0, LevAt M ρ r u0 ∧ ¬ lt (ρ.v r) u0 = true ∧ g ∈ comps u0 (qnS M ρ r L q)
  · obtain ⟨u0, hu0, hu0V, hg0⟩ := hvis
    have hlt : u < u0 := lt_of_not_ge (hno u0 hu0)
    rcases hV u0 hu0 hu0V g hg0 with h1 | h1 | ⟨d, hd, hgd⟩
    · exfalso
      apply hgq
      have hvq := qn_vqlt hM hS I hlen hr hq hqr
      exact le_trans h1 (le_of_lt (psi_lt_psi_z_iff.mpr (Or.inl hvq)))
    · exact Or.inl h1
    · exact Or.inr (Or.inr ⟨d, comps_mono (le_of_lt hlt) hd, hgd⟩)
  · exact h hLc u huV hno g hg hgq (fun u0 hu0 hu0V hmem => hvis ⟨u0, hu0, hu0V, hmem⟩)

/-- **`T2SeedQNDomF` from the residuals `QNCornerF2`, `QNCornerV2` and `QNLowF2`.** -/
theorem t2SeedQNDomF_of_res3 (hCorF : QNCornerF2 M ρ r L q Lc) (hCorV : QNCornerV2 M ρ r L q Lc)
    (hLow : QNLowF2 M ρ r L q Lc) : T2SeedQNDomF M ρ r L q Lc :=
  t2SeedQNDomF_of_res2 hM hS I hlen hr hq hqr hCL hCorF
    (qnLowF_of2 hM hS I hlen hr hq hqr hCL (t2VRAQNDom_of_corner2 hM hS I hlen hr hq hqr hCL hCorV) hLow)

end

/-- **The field `qnDomF` of `SeedVFResV3R21`** (in `hVF21` of `translation_order_res30`) from the residuals
`QNCornerF2`, `QNCornerV2` and `QNLowF2`. -/
theorem qnDomF_of_res3
    (hCorF : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → QNCornerF2 M ρ r L q Lc))
    (hCorV : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Lc ≠ [] → QNCornerV2 M ρ r L q Lc))
    (hLow : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → QNLowF2 M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc) := by
  intro M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL
  by_cases hLc : Lc = []
  · intro hne; exact absurd hLc hne
  · exact t2SeedQNDomF_of_res3 C.std C.ne (coreW C.S C.I) hlen hr hq hqr hCL
      (hCorF M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL)
      (hCorV M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL hLc)
      (hLow M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL)

/-- **Both targets from `QNNoCorner` (at the steps with `Lc ≠ []`) and `QNLowF2`.** -/
theorem qn_targets_of_noCorner2
    (hNo : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Lc ≠ [] → QNNoCorner M ρ r L q Lc))
    (hLow : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → QNLowF2 M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc) ∧
    T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc) := by
  refine ⟨hQNd_of_corner2 (fun M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL hLc =>
      (hNo M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL hLc).toV), ?_⟩
  intro M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL
  by_cases hLc : Lc = []
  · intro hne; exact absurd hLc hne
  · have hN := hNo M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL hLc
    exact t2SeedQNDomF_of_res3 C.std C.ne (coreW C.S C.I) hlen hr hq hqr hCL hN.toF hN.toV
      (hLow M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL)

#print axioms qnLowF_of2
#print axioms t2SeedQNDomF_of_res3
#print axioms qnDomF_of_res3
#print axioms qn_targets_of_noCorner2

end Ytosk.AQN
