/-
**t = 2: the root edge is proved when the added summand has the subscript `0` or `V` (agent CpV, 2026-11-15).**

Upgrade case: `V = v_M(r)`, `V′ = qnS M ρ r L q = V + W`, `W = ω^(1 + Σ bump terms of q in M before x) = ψ_w(Y)`.
`KAEdge V V′ u` holds
- if `w = 0`: a lost summand of `V` is `ψ_0(b)` with `b < Y`; its components at the level `0` are `≤ b < Y`, and
  `Y` is a component of `W` (`comps_below_psi0`, V3VAncInd); there are none at a positive level. This is the third
  alternative of `KAEdge`.
- if `w = V`: the second alternative.
- if `w < u`: a lost summand is below `ψ_w(Y)` and has no component at the level `u` (`comps_below_high`, V3VAncPos).
- if `u = w`: a lost summand with a component at `w` is `ψ_w(b)` with `b < Y`, and the standard form bounds its
  components at `w` by `b` (`kAEdge_add_same`).
The residual `RootEdgeW` keeps the steps with `w ≠ 0`, `w ≠ V` and the levels `u < w`.
-/
import Ytosk.V3ACpVEdgeOff
import Ytosk.V3ACpVVDom2

namespace Ytosk.ACpV

open T Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **The root edge for `V′ = V + ψ_0(Y)`.** -/
theorem kAEdge_add_psi0 {V Y u : T} (hV : isOT V = true) : KAEdge V (add V (psi z Y z)) u := by
  intro q hq hq' g hg
  have hqW : q < psi z Y z := by
    by_contra hge
    exact hq' (mem_summands_add_of_ge hV hq hge)
  obtain ⟨a, b, rfl⟩ := G.mem_summands_form hq
  have hqot : isOT (psi a b z) = true := isOT_of_mem_summands hV hq
  obtain ⟨d, hd, hgd⟩ := comps_below_psi0 (psi a b z) hqot hqW u g hg
  have hlast : last (add V (psi z Y z)) = psi z Y z := last_add_single V z Y
  refine Or.inr (Or.inr ⟨by rw [hlast]; exact hqW, d, ?_, hgd⟩)
  obtain ⟨P, hP, _⟩ := add_eq_app_prefix V (psi z Y z)
  rw [hP, comps_app]
  exact List.mem_append_right _ hd

/-- **The root edge for `V′ = V + ψ_V(Y)`.** -/
theorem kAEdge_add_self {V Y u : T} : KAEdge V (add V (psi V Y z)) u := by
  intro q hq hq' g hg
  refine Or.inr (Or.inl ?_)
  rw [last_add_single]
  rfl

/-- **The root edge for `V′ = V + ψ_w(Y)` at a level `u > w`**: a lost summand has no component at `u`. -/
theorem kAEdge_add_high {V w Y u : T} (hV : isOT V = true) (hwu : w < u) :
    KAEdge V (add V (psi w Y z)) u := by
  intro q hq hq' g hg
  have hqW : q < psi w Y z := by
    by_contra hge
    exact hq' (mem_summands_add_of_ge hV hq hge)
  obtain ⟨a, b, rfl⟩ := G.mem_summands_form hq
  have hqot : isOT (psi a b z) = true := isOT_of_mem_summands hV hq
  rw [comps_below_high hwu (psi a b z) hqot hqW] at hg
  simp at hg

/-- **The root edge for `V′ = V + ψ_w(Y)` at the level `w`**: a lost summand is `ψ_a(b)` with `a < w` (no component
at `w`) or `a = w`, `b < Y` (its components at `w` are `b`, those of `b`, which are below `b` by the standard form,
and those of `w`). -/
theorem kAEdge_add_same {V w Y : T} (hV : isOT V = true) : KAEdge V (add V (psi w Y z)) w := by
  intro q hq hq' g hg
  have hqW : q < psi w Y z := by
    by_contra hge
    exact hq' (mem_summands_add_of_ge hV hq hge)
  obtain ⟨a, b, rfl⟩ := G.mem_summands_form hq
  have hqot : isOT (psi a b z) = true := isOT_of_mem_summands hV hq
  have hlast : last (add V (psi w Y z)) = psi w Y z := last_add_single V w Y
  have hww : ¬ w < w := lt_irrefl' w
  have hin : ∀ {d : T}, d ∈ comps w (psi w Y z) → d ∈ comps w (add V (psi w Y z)) := by
    intro d hd
    obtain ⟨P, hP, _⟩ := add_eq_app_prefix V (psi w Y z)
    rw [hP, comps_app]
    exact List.mem_append_right _ hd
  refine Or.inr (Or.inr ⟨by rw [hlast]; exact hqW, ?_⟩)
  rcases psi_lt_psi_z_iff.mp hqW with haw | ⟨haw, hbY⟩
  · simp only [comps, List.mem_append] at hg
    rcases hg with hg | hg
    · rw [if_pos (show lt a w = true from haw)] at hg; simp at hg
    · simp at hg
  · subst haw
    simp only [comps, List.mem_append] at hg
    rcases hg with hg | hg
    · rw [if_neg (show ¬ lt a a = true from hww)] at hg
      simp only [List.mem_cons, List.mem_append] at hg
      rcases hg with rfl | hg | hg
      · exact ⟨Y, hin (comps_psi_mem_of hww (Or.inl rfl)), le_of_lt hbY⟩
      · exact ⟨Y, hin (comps_psi_mem_of hww (Or.inl rfl)), le_of_lt (lt_trans' (comps_lt hqot g hg) hbY)⟩
      · exact ⟨g, hin (comps_psi_mem_of hww (Or.inr (Or.inr (Or.inl hg)))), le_refl _⟩
    · simp at hg

/-- **Residual (upgrade case; the subscript `w` of the added summand is neither `0` nor `v_M(r)`, and `u < w`)**:
the root edge for `V = v_M(r)` and `V′ = qnS M ρ r L q`, at the level `u`. -/
def RootEdgeW (M : Mat) (ρ : Valn) (u : T) : Prop :=
  ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    lev (last (qnS M ρ r L q)) ≠ z → lev (last (qnS M ρ r L q)) ≠ ρ.v r →
    u < lev (last (qnS M ρ r L q)) →
    KAEdge (ρ.v r) (qnS M ρ r L q) u

/-- `RootEdgeMU` from `RootEdgeW` (the value `v_M(r)` is standard). -/
theorem rootEdgeMU_of_W {M : Mat} {ρ : Valn} {u : T}
    (hot : ∀ r, r < M.length → isOT (ρ.v r) = true) (h : RootEdgeW M ρ u) : RootEdgeMU M ρ u := by
  intro r L q hlen hr hq hqr
  obtain ⟨w, Y, hW⟩ := omega_psi_form (sumN (one ::
    ((children M q).filter (fun d => decide (d < r + L))).map (bumpTerm M ρ q)))
  have hqnS : qnS M ρ r L q = add (ρ.v r) (psi w Y z) := by unfold qnS; rw [hW]
  have hlast : last (qnS M ρ r L q) = psi w Y z := by rw [hqnS, last_add_single]
  by_cases hw0 : w = z
  · rw [hqnS, hw0]
    exact kAEdge_add_psi0 (hot r (by omega))
  · by_cases hwV : w = ρ.v r
    · rw [hqnS, hwV]
      exact kAEdge_add_self
    · by_cases hwu : w < u
      · rw [hqnS]
        exact kAEdge_add_high (hot r (by omega)) hwu
      · by_cases huw : u = w
        · rw [hqnS, huw]
          exact kAEdge_add_same (hot r (by omega))
        · exact h r L q hlen hr hq hqr (by rw [hlast]; exact hw0) (by rw [hlast]; exact hwV)
            (by rw [hlast]; exact lt_of_le_of_ne (not_lt.mp hwu) huw)

/-- **The root edge at the copy frames** from `RootEdgeW` at the levels of the copy frames. -/
theorem t2VRAK_KAEdge_of_W
    (hW : V3Main.T2AtV3 (fun M ρ => T2VRAK (fun _ _ _ _ _ u => RootEdgeW M ρ u) M)) :
    V3Main.T2AtV3 (fun M _ => T2VRAK (fun V V' _ _ _ u => KAEdge V V' u) M) :=
  t2VRAK_KAEdge_of_MU
    (fun M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV =>
      rootEdgeMU_of_W (fun r' hr' => C.I.good.ot_v r' hr')
        (hW M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV))
    t2VRAK_KAEdgeOff

/-- **The hypothesis `hAGP` of `translation_order_res30`** from `RootEdgeW` at the levels of the copy frames and
`KG3`. -/
theorem t2VRAK_KAG2P_of_W3
    (hW : V3Main.T2AtV3 (fun M ρ => T2VRAK (fun _ _ _ _ _ u => RootEdgeW M ρ u) M))
    (hG : V3Main.T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => KG3 V a Lv cv u) M)) :
    V3Main.T2AtV3 (fun M _ => T2VRAK V3Main.SeedPF.KAG2P M) :=
  t2VRAK_KAG2P_of_edge3 (t2VRAK_KAEdge_of_W hW) hG

#print axioms kAEdge_add_psi0
#print axioms kAEdge_add_high
#print axioms kAEdge_add_same
#print axioms t2VRAK_KAEdge_of_W
#print axioms t2VRAK_KAG2P_of_W3

end Ytosk.ACpV
