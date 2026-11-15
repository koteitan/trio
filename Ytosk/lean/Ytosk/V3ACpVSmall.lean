/-
**t = 2: the summands below `ε_0` are harmless in the residuals of the copy frames (agent CpV, 2026-11-15).**

A standard summand `q < ε_0 = ψ_0(Ω_1)` is `ψ_0(b)` with `b < Ω_1`; its components (at the level `0`; there are none
at a positive level) are `≤ b < Ω_1` (`comps_small`). `Ω_1 ≤ Ω_X` for every `X ≠ 0`. So in `VDomUR2` and in the root
edge `KAEdge` only the summands `≥ ε_0` are left:
- `VDomUR3`: `VDomUR2` for the summands that are not below `ε_0`;
- `KAEdgeB`, `RootEdgeWB`: the root edge for the lost summands that are not below `ε_0`.
-/
import Ytosk.V3ACpVEdgeW

namespace Ytosk.ACpV

open T Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- `ε_0 = ψ_0(Ω_1)`. -/
def eps0 : T := psi z (psi one z z) z

/-- **The components of a standard summand below `ε_0` are below `Ω_1`.** -/
theorem comps_small {q u g : T} (hq : isOT q = true) (hs : ∃ a b, q = psi a b z) (hlt : q < eps0)
    (hg : g ∈ comps u q) : g < psi one z z := by
  obtain ⟨a, b, rfl⟩ := hs
  have hlt' : psi a b z < psi z (psi one z z) z := hlt
  rcases psi_lt_psi_z_iff.mp hlt' with h | ⟨ha, hb⟩
  · exact absurd h (T.not_lt_z a)
  · subst ha
    simp only [comps, List.mem_append] at hg
    rcases hg with hg | hg
    · by_cases hc : lt z u = true
      · rw [if_pos hc] at hg; simp at hg
      · rw [if_neg hc] at hg
        have hu : u = z := by
          cases u with
          | z => rfl
          | psi a' b' c' => exact absurd (T.z_lt_psi a' b' c') hc
        subst hu
        simp only [List.mem_cons, List.mem_append] at hg
        rcases hg with rfl | hg | hg
        · exact hb
        · exact lt_trans' (comps_lt hq g hg) hb
        · simp at hg
    · simp at hg

/-- `Ω_1 ≤ Ω_X` for `X ≠ 0`. -/
theorem om_one_le {X : T} (h : X ≠ z) : psi one z z ≤ psi X z z := by
  rcases (le_iff _ _).mp (one_le_of_ne_z h) with h' | h'
  · exact psi_le_psi_of (Or.inl h')
  · rw [← h']

/-! ## `VDomU` -/

/-- **The residual of `VDomU`, split, without the summands below `ε_0`.** -/
def VDomUR3 (M : Mat) (V V' a : T) (Lv : List T) (u : T) : Prop :=
  (∀ q ∈ summands V, ¬ q < eps0 → AbsBase V V' u (desc V (size a) a) q → ∀ g ∈ comps u q,
    g ≤ psi (shf V V' a) z z ∨ g ≤ sh V V' (spArg a z (sumN Lv)) ∨ ∃ d ∈ comps u (shf V V' a), g ≤ d) ∧
  ((∃ r L q, r + L + 1 = M.length ∧ par M 2 (r + L) = some r ∧ par M 0 (r + L) = some q ∧ q ≠ r) →
    ¬ last V' < eps0 → AbsBase V V' u (desc V (size a) a) (last V') → ∀ g ∈ comps u (last V'),
    g ≤ psi (shf V V' a) z z ∨ g ≤ sh V V' (spArg a z (sumN Lv)) ∨ ∃ d ∈ comps u (shf V V' a), g ≤ d)

/-- **`VDomUR2` at the copy frames from `VDomUR3`.** -/
theorem t2VRAK_VDomUR2_of_3
    (h : V3Main.T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomUR3 M V V' a Lv u) M)) :
    V3Main.T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomUR2 M V V' a Lv u) M) := by
  intro M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV
  have h3 := h M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV
  obtain ⟨_, _, hV'ot, hVV⟩ :=
    V3Main.t2CopyResV3 C.std C.ne (V3Main.coreW C.S C.I) hz h2 r L hlen hr n hn σ ρP hCN hCP hGP
  have hrP : r < (G2 M r L (n - 1)).length := Nat.lt_of_le_of_lt hri hi
  have hVot : isOT (ρP.v r) = true := hGP.ot_v r hrP
  have haot : isOT (ρP.v i) = true := hGP.ot_v i hi
  have hVa : ρP.v r ≤ ρP.v i := v_le_of_le1 (vMono1_of hCP hGP) (i + 1) r i (Nat.lt_succ_self i) hg
  have hV'ne : σ.v (r + L) ≠ z := by
    intro h0; rw [h0] at hVV; exact T.not_lt_z _ hVV
  have hfne : shf (ρP.v r) (σ.v (r + L)) (ρP.v i) ≠ z := by
    intro h0
    have hle := le_shf hVot hV'ot (le_of_lt hVV) haot hVa
    rw [h0] at hle
    rcases (le_iff _ _).mp hle with h' | h'
    · exact T.not_lt_z _ h'
    · exact hV'ne h'
  have hOm := om_one_le hfne
  refine ⟨fun q hqV hq g hgq => ?_, fun hup hq g hgq => ?_⟩
  · by_cases hs : q < eps0
    · exact Or.inl (le_trans (le_of_lt (comps_small (isOT_of_mem_summands hVot hqV)
        (G.mem_summands_form hqV) hs hgq)) hOm)
    · exact h3.1 q hqV hs hq g hgq
  · by_cases hs : last (σ.v (r + L)) < eps0
    · exact Or.inl (le_trans (le_of_lt (comps_small (isOT_last hV'ot) (last_psi_form hV'ne) hs hgq)) hOm)
    · exact h3.2 hup hs hq g hgq

/-- **The hypothesis `hVD` of `translation_order_res30`** from the residual `VDomUR3` at the copy frames. -/
theorem t2VRAK_VDomU_of_R3
    (h : V3Main.T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomUR3 M V V' a Lv u) M)) :
    V3Main.T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M) :=
  t2VRAK_VDomU_of_R2 (t2VRAK_VDomUR2_of_3 h)

/-- `VDomUR3` is a restriction of `VDomU`. -/
theorem vDomUR3_of_vDomU {M : Mat} {V V' a : T} {Lv : List T} {u : T} (hV' : V' ≠ z)
    (h : VDomU V V' a Lv u) : VDomUR3 M V V' a Lv u :=
  ⟨fun q _ _ hq g hgq => h g (comps_of_mem_summands hq.1 hgq),
    fun _ _ _ g hgq => h g (comps_of_mem_summands (last_mem_summands hV') hgq)⟩

/-! ## The root edge -/

/-- **The root edge for the lost summands that are not below `ε_0`.** -/
def KAEdgeB (V V' u : T) : Prop :=
  ∀ q ∈ summands V, q ∉ summands V' → ¬ q < eps0 → ∀ g ∈ comps u q,
    g ≤ psi V' z z ∨ lev (last V') = V ∨ (q < last V' ∧ ∃ d ∈ comps u V', g ≤ d)

theorem kAEdge_of_B {V V' u : T} (hV : isOT V = true) (hV' : V' ≠ z) (h : KAEdgeB V V' u) :
    KAEdge V V' u := by
  intro q hq hq' g hg
  by_cases hs : q < eps0
  · exact Or.inl (le_trans (le_of_lt (comps_small (isOT_of_mem_summands hV hq)
      (G.mem_summands_form hq) hs hg)) (om_one_le hV'))
  · exact h q hq hq' hs g hg

/-- **Residual (upgrade case; the subscript `w` of the added summand is neither `0` nor `v_M(r)`, and `u < w`)**:
the root edge for `V = v_M(r)` and `V′ = qnS M ρ r L q`, at the level `u`, for the lost summands that are not
below `ε_0`. -/
def RootEdgeWB (M : Mat) (ρ : Valn) (u : T) : Prop :=
  ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    lev (last (qnS M ρ r L q)) ≠ z → lev (last (qnS M ρ r L q)) ≠ ρ.v r →
    u < lev (last (qnS M ρ r L q)) →
    KAEdgeB (ρ.v r) (qnS M ρ r L q) u

theorem rootEdgeW_of_B {M : Mat} {ρ : Valn} {u : T}
    (hot : ∀ r, r < M.length → isOT (ρ.v r) = true) (h : RootEdgeWB M ρ u) : RootEdgeW M ρ u := by
  intro r L q hlen hr hq hqr hw0 hwV hwu
  refine kAEdge_of_B (hot r (by omega)) ?_ (h r L q hlen hr hq hqr hw0 hwV hwu)
  intro h0
  rw [h0] at hw0
  exact hw0 rfl

/-- **A stronger form without components** (measured, not needed for the reduction): in the same case no summand of
`v_M(r)` is lost in `qnS M ρ r L q`. -/
def RootEdgeS (M : Mat) (ρ : Valn) (u : T) : Prop :=
  ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    lev (last (qnS M ρ r L q)) ≠ z → lev (last (qnS M ρ r L q)) ≠ ρ.v r →
    u < lev (last (qnS M ρ r L q)) →
    ∀ s ∈ summands (ρ.v r), s ∈ summands (qnS M ρ r L q)

theorem rootEdgeWB_of_S {M : Mat} {ρ : Valn} {u : T} (h : RootEdgeS M ρ u) : RootEdgeWB M ρ u :=
  fun r L q hlen hr hq hqr hw0 hwV hwu s hs hs' _ _ _ =>
    absurd (h r L q hlen hr hq hqr hw0 hwV hwu s hs) hs'

/-- **The hypothesis `hAGP` of `translation_order_res30`** from `RootEdgeWB` at the levels of the copy frames and
`KG3`. -/
theorem t2VRAK_KAG2P_of_WB3
    (hW : V3Main.T2AtV3 (fun M ρ => T2VRAK (fun _ _ _ _ _ u => RootEdgeWB M ρ u) M))
    (hG : V3Main.T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => KG3 V a Lv cv u) M)) :
    V3Main.T2AtV3 (fun M _ => T2VRAK V3Main.SeedPF.KAG2P M) :=
  t2VRAK_KAG2P_of_W3
    (fun M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV =>
      rootEdgeW_of_B (fun r' hr' => C.I.good.ot_v r' hr')
        (hW M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV))
    hG

#print axioms comps_small
#print axioms t2VRAK_VDomU_of_R3
#print axioms vDomUR3_of_vDomU
#print axioms t2VRAK_KAG2P_of_WB3
#print axioms rootEdgeWB_of_S

end Ytosk.ACpV
