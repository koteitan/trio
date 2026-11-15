/-
**t = 2: the residual `VDomUR` split by the shape of `V′` (agent CpV, 2026-11-15).**

At a copy frame `V = v_P(r) = v_M(r)` (`vP_eq_ctx`), and `V′ = v_N(r + L)` is `V + 1` or, for `q = P_0(x) ≠ r`,
`qnS M ρ r L q = V + W` with `W = ω^(…)` a single summand (`vx_shape_ctx`). So a summand of `V′` is a summand of `V`,
or `1`, or (upgrade case) the last summand `W` of `V′`. The components of `1` are `0`.

The residual `VDomUR2`: the alternatives of `VDomU` for the components of
- (A) a summand `q` of `V` with `AbsBase` (then the head of `a* − V` has a subscript strictly below `V`),
- (B) in the upgrade case, the last summand of `V′` when it has `AbsBase`.
-/
import Ytosk.V3ACpVVDom
import Ytosk.V3ACpVEdgeOff

namespace Ytosk.ACpV

open T Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- A summand of `V + ψ_s(y)` is a summand of `V` or the added summand. -/
theorem mem_summands_add_single {V s y q : T} (h : q ∈ summands (add V (psi s y z))) :
    q ∈ summands V ∨ q = psi s y z := by
  obtain ⟨P, hP, hPs⟩ := add_eq_app_prefix V (psi s y z)
  rw [hP, summands_app] at h
  rcases List.mem_append.mp h with h | h
  · exact Or.inl (hPs q h)
  · simp only [summands, List.mem_cons] at h
    rcases h with h | h
    · exact Or.inr h
    · simp at h

/-- The last summand of `V + ψ_s(y)` is the added summand. -/
theorem last_add_single (V s y : T) : last (add V (psi s y z)) = psi s y z := by
  obtain ⟨P, hP, _⟩ := add_eq_app_prefix V (psi s y z)
  rw [hP, last_app P (by simp)]
  rfl

/-- The only component of `1` is `0`. -/
theorem comps_one {u g : T} (h : g ∈ comps u one) : g = z := by
  have hg : g ∈ comps u (psi z z z) := h
  simp only [comps, List.append_nil] at hg
  by_cases hc : lt z u = true
  · rw [if_pos hc] at hg; simp at hg
  · rw [if_neg hc] at hg; simpa using hg

/-- **The residual of `VDomU`, split**: (A) the summands of `V` with `AbsBase`; (B) in the upgrade case
(`q = P_0(x) ≠ r`), the last summand of `V′` when it has `AbsBase`. -/
def VDomUR2 (M : Mat) (V V' a : T) (Lv : List T) (u : T) : Prop :=
  (∀ q ∈ summands V, AbsBase V V' u (desc V (size a) a) q → ∀ g ∈ comps u q,
    g ≤ psi (shf V V' a) z z ∨ g ≤ sh V V' (spArg a z (sumN Lv)) ∨ ∃ d ∈ comps u (shf V V' a), g ≤ d) ∧
  ((∃ r L q, r + L + 1 = M.length ∧ par M 2 (r + L) = some r ∧ par M 0 (r + L) = some q ∧ q ≠ r) →
    AbsBase V V' u (desc V (size a) a) (last V') → ∀ g ∈ comps u (last V'),
    g ≤ psi (shf V V' a) z z ∨ g ≤ sh V V' (spArg a z (sumN Lv)) ∨ ∃ d ∈ comps u (shf V V' a), g ≤ d)

/-- **`VDomUR` at the copy frames from `VDomUR2`.** -/
theorem t2VRAK_VDomUR_of_2
    (h : V3Main.T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomUR2 M V V' a Lv u) M)) :
    V3Main.T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomUR V V' a Lv u) M) := by
  intro M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV
  have h2' := h M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV
  have hVM : ρP.v r = ρ.v r := vP_eq_ctx C hz h2 hlen hr hn hCP hri hCL
  intro q hq g hgq
  have hqV' : q ∈ summands (σ.v (r + L)) := hq.1
  rcases vx_shape_ctx C hz h2 hlen hr hn hCN with h1 | ⟨q0, hq0, hqr, h3⟩
  · rw [h1, summands_app, ← hVM] at hqV'
    rcases List.mem_append.mp hqV' with hqV | hq1
    · exact h2'.1 q hqV hq g hgq
    · have hq1' : q = one := by
        have : q ∈ summands (psi z z z) := hq1
        simpa [summands] using this
      rw [hq1'] at hgq
      rw [comps_one hgq]
      exact Or.inl (z_le _)
  · obtain ⟨s, y, hW⟩ := omega_psi_form (sumN (one ::
      ((children M q0).filter (fun d => decide (d < r + L))).map (bumpTerm M ρ q0)))
    have hqnS : qnS M ρ r L q0 = add (ρ.v r) (psi s y z) := by unfold qnS; rw [hW]
    rw [h3, hqnS, ← hVM] at hqV'
    rcases mem_summands_add_single hqV' with hqV | hqW
    · exact h2'.1 q hqV hq g hgq
    · have hlast : last (σ.v (r + L)) = q := by
        rw [h3, hqnS, last_add_single, hqW]
      have hq' : AbsBase (ρP.v r) (σ.v (r + L)) u (desc (ρP.v r) (size (ρP.v i)) (ρP.v i))
          (last (σ.v (r + L))) := by rw [hlast]; exact hq
      have hgq' : g ∈ comps u (last (σ.v (r + L))) := by rw [hlast]; exact hgq
      exact h2'.2 ⟨r, L, q0, hlen, hr, hq0, hqr⟩ hq' g hgq'

/-- **The hypothesis `hVD` of `translation_order_res30`** from the residual `VDomUR2` at the copy frames. -/
theorem t2VRAK_VDomU_of_R2
    (h : V3Main.T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomUR2 M V V' a Lv u) M)) :
    V3Main.T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M) :=
  t2VRAK_VDomU_of_R (t2VRAK_VDomUR_of_2 h)

/-- `VDomUR2` is a restriction of `VDomU`. -/
theorem vDomUR2_of_vDomU {M : Mat} {V V' a : T} {Lv : List T} {u : T} (hV' : V' ≠ z)
    (h : VDomU V V' a Lv u) : VDomUR2 M V V' a Lv u :=
  ⟨fun q _ hq g hgq => h g (comps_of_mem_summands hq.1 hgq),
    fun _ _ g hgq => h g (comps_of_mem_summands (last_mem_summands hV') hgq)⟩

#print axioms t2VRAK_VDomUR_of_2
#print axioms t2VRAK_VDomU_of_R2
#print axioms vDomUR2_of_vDomU

end Ytosk.ACpV
