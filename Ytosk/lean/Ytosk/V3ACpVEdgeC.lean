/-
**t = 2: in the root edge, a lost summand that is a summand of the subscript `w` is harmless (agent CpV, 2026-11-15).**

`V′ = V + ψ_w(Y)`, `u ≤ w`. If a lost summand `s` of `V` is also a summand of `w`, its components at `u` are
components of `w`, hence of `ψ_w(Y)`, hence of `V′`: the third alternative of `KAEdge` with `d = g`.
(For `w = V` this is every summand of `V`; in the measured steps with `0 < w < V`, `w` is the `v` of a row-1 ancestor
of `r`, and `V` shares summands with it.)
The residual `RootEdgeWC` asks the root edge only for the lost summands that are not below `ε_0` and not summands
of `w`.
-/
import Ytosk.V3ACpVSmall

namespace Ytosk.ACpV

open T Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **The root edge for the lost summands that are not below `ε_0` and not summands of the subscript of the last
summand of `V′`.** -/
def KAEdgeC (V V' u : T) : Prop :=
  ∀ q ∈ summands V, q ∉ summands V' → ¬ q < eps0 → q ∉ summands (lev (last V')) → ∀ g ∈ comps u q,
    g ≤ psi V' z z ∨ lev (last V') = V ∨ (q < last V' ∧ ∃ d ∈ comps u V', g ≤ d)

/-- **`KAEdgeB` from `KAEdgeC`** for `V′ = V + ψ_w(Y)` and a level `u ≤ w`. -/
theorem kAEdgeB_of_C {V w Y u : T} (hV : isOT V = true) (hwu : ¬ w < u)
    (h : KAEdgeC V (add V (psi w Y z)) u) : KAEdgeB V (add V (psi w Y z)) u := by
  intro q hq hq' hs g hg
  have hlast : last (add V (psi w Y z)) = psi w Y z := last_add_single V w Y
  by_cases hw : q ∈ summands w
  · have hqW : q < psi w Y z := by
      by_contra hge
      exact hq' (mem_summands_add_of_ge hV hq hge)
    refine Or.inr (Or.inr ⟨by rw [hlast]; exact hqW, g, ?_, le_refl _⟩)
    have hgw : g ∈ comps u w := comps_of_mem_summands hw hg
    obtain ⟨P, hP, _⟩ := add_eq_app_prefix V (psi w Y z)
    rw [hP, comps_app]
    exact List.mem_append_right _ (comps_psi_mem_of hwu (Or.inr (Or.inr (Or.inl hgw))))
  · exact h q hq hq' hs (by rw [hlast]; exact hw) g hg

/-- **Residual (upgrade case; the subscript `w` of the added summand is neither `0` nor `v_M(r)`, and `u < w`)**:
the root edge for `V = v_M(r)` and `V′ = qnS M ρ r L q`, at the level `u`, for the lost summands that are not
below `ε_0` and not summands of `w`. -/
def RootEdgeWC (M : Mat) (ρ : Valn) (u : T) : Prop :=
  ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    lev (last (qnS M ρ r L q)) ≠ z → lev (last (qnS M ρ r L q)) ≠ ρ.v r →
    u < lev (last (qnS M ρ r L q)) →
    KAEdgeC (ρ.v r) (qnS M ρ r L q) u

theorem rootEdgeWB_of_C {M : Mat} {ρ : Valn} {u : T}
    (hot : ∀ r, r < M.length → isOT (ρ.v r) = true) (h : RootEdgeWC M ρ u) : RootEdgeWB M ρ u := by
  intro r L q hlen hr hq hqr hw0 hwV hwu
  have hC := h r L q hlen hr hq hqr hw0 hwV hwu
  obtain ⟨w, Y, hW⟩ := omega_psi_form (sumN (one ::
    ((children M q).filter (fun d => decide (d < r + L))).map (bumpTerm M ρ q)))
  have hqnS : qnS M ρ r L q = add (ρ.v r) (psi w Y z) := by unfold qnS; rw [hW]
  have hlast : last (qnS M ρ r L q) = psi w Y z := by rw [hqnS, last_add_single]
  rw [hlast] at hwu
  have hwu' : ¬ w < u := not_lt.mpr (le_of_lt hwu)
  rw [hqnS] at hC ⊢
  exact kAEdgeB_of_C (hot r (by omega)) hwu' hC

/-- **The hypothesis `hAGP` of `translation_order_res30`** from `RootEdgeWC` at the levels of the copy frames and
`KG3`. -/
theorem t2VRAK_KAG2P_of_WC3
    (hW : V3Main.T2AtV3 (fun M ρ => T2VRAK (fun _ _ _ _ _ u => RootEdgeWC M ρ u) M))
    (hG : V3Main.T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => KG3 V a Lv cv u) M)) :
    V3Main.T2AtV3 (fun M _ => T2VRAK V3Main.SeedPF.KAG2P M) :=
  t2VRAK_KAG2P_of_WB3
    (fun M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV =>
      rootEdgeWB_of_C (fun r' hr' => C.I.good.ot_v r' hr')
        (hW M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV))
    hG

/-- The stronger form without components gives `RootEdgeWC`. -/
theorem rootEdgeWC_of_S {M : Mat} {ρ : Valn} {u : T} (h : RootEdgeS M ρ u) : RootEdgeWC M ρ u :=
  fun r L q hlen hr hq hqr hw0 hwV hwu s hs hs' _ _ _ _ =>
    absurd (h r L q hlen hr hq hqr hw0 hwV hwu s hs) hs'

#print axioms kAEdgeB_of_C
#print axioms t2VRAK_KAG2P_of_WC3
#print axioms rootEdgeWC_of_S

end Ytosk.ACpV
