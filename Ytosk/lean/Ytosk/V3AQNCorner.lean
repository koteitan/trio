/-
**qn (t = 2): the components `B + g′` of `s′` (the corner) are narrowed (agent QN, 2026-11-15).**

`V3AQNPath` leaves, for `Lc ≠ []`, the components of `s′ = V + ω^S` of the form `B + g′` (`B ≠ 0` the state before `q`,
`g′ ≠ 0`, `g′ < Ω_{v(q)}`). Here:
- at the level `V` there is no such component (`qn_no_corner_V`): `VSmallF` of `M` at the frame `(r, Lc, q)` bounds the
  components of `v_M(q)` at the level `V` by `Ω_{v(q)}` or `B`, and `B + g′` exceeds both;
- where such a component of `ω^S` exists, every summand of `B` has its level above `v(q)` (`qn_corner_levels`): a
  summand at the level `v(q)` would make `B + g′` larger in size than `ω^S`.
So the residuals are needed only at the proper path levels of `r` (`PathLvAll`) and when every summand of `B` has its
level above `v(q)`: `QNCornerV2`, `QNCornerF2`. `QNNoCorner` (no such component at a path level) gives both.

These residuals are false in general: at the standard matrix `CexV.M` of `V3AQNCexQN.lean` a component `B + g′` exists at
the path level `0` and escapes the bounds (measured, `agents/…/qn-dom-f/graft3.py`; `CexV.not_t2VRAQNDom`).
-/
import Ytosk.V3AQNPath

namespace Ytosk.AQN
open T Classical V3Main V3Main.SeedPF WfExQ1 WfExQ2

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- `ω^X` is smaller in size than `V + ω^(X+1)`. -/
theorem size_omega_lt_add_succ {X : T} (hX : isOT X = true) (V : T) :
    size (omega X) < size (add V (omega (succ X))) := by
  obtain ⟨s, A, h1, h2⟩ := omega_succ_form hX
  have h3 := size_le_add (W := omega (succ X)) V
  rw [h2] at h3 ⊢
  rw [h1]
  simp only [size, succ, size_app, one] at h3 ⊢
  omega

/-! ## The residuals at the proper path levels -/

/-- **Residual (qn, the path levels of `r`)**: `T2VRAQNDom` for the components of `s′` of the form `B + g′`
(`B ≠ 0`, every summand of `B` at a level above `v(q)`, `g′ ≠ 0`, `g′ < Ω_{v(q)}`) at a path level of `r`. -/
def QNCornerV2 (M : Mat) (ρ : Valn) (r L q : Nat) (Lc : List Nat) : Prop :=
  t2B (ρ.v r) ρ Lc ≠ z → (∀ β ∈ summands (t2B (ρ.v r) ρ Lc), ρ.v q < lev β) →
    ∀ u, PathLvAll M ρ r u → ¬ lt (ρ.v r) u = true →
    ∀ g', g' ≠ z → g' < psi (ρ.v q) z z → app (t2B (ρ.v r) ρ Lc) g' ∈ comps u (qnS M ρ r L q) →
      app (t2B (ρ.v r) ρ Lc) g' ≤ psi (qnS M ρ r L q) z z ∨
        ∃ d ∈ comps u (ρ.v r), app (t2B (ρ.v r) ρ Lc) g' ≤ d

/-- **Residual (qn, the cuts at or above a path level of `r`)**: `T2SeedQNDomF` for the components of `s′` of the form
`B + g′` (`B ≠ 0`, every summand of `B` at a level above `v(q)`, `g′ ≠ 0`, `g′ < Ω_{v(q)}`). -/
def QNCornerF2 (M : Mat) (ρ : Valn) (r L q : Nat) (Lc : List Nat) : Prop :=
  t2B (ρ.v r) ρ Lc ≠ z → (∀ β ∈ summands (t2B (ρ.v r) ρ Lc), ρ.v q < lev β) →
    ∀ u, ¬ lt (ρ.v r) u = true → ∀ u0, PathLvAll M ρ r u0 → u0 ≤ u →
    ∀ g', g' ≠ z → g' < psi (ρ.v q) z z → app (t2B (ρ.v r) ρ Lc) g' ∈ comps u (qnS M ρ r L q) →
      app (t2B (ρ.v r) ρ Lc) g' ≤ psi (qnS M ρ r L q) z z ∨
        (∃ d ∈ comps u (t2B (ρ.v r) ρ Lc), app (t2B (ρ.v r) ρ Lc) g' ≤ d) ∨
        ∃ d ∈ comps u (ρ.v r), app (t2B (ρ.v r) ρ Lc) g' ≤ d

/-- **A stronger residual (qn)**: at a path level of `r` no component of `s′` has the form `B + g′`
(`B ≠ 0`, every summand of `B` at a level above `v(q)`, `g′ ≠ 0`, `g′ < Ω_{v(q)}`). -/
def QNNoCorner (M : Mat) (ρ : Valn) (r L q : Nat) (Lc : List Nat) : Prop :=
  t2B (ρ.v r) ρ Lc ≠ z → (∀ β ∈ summands (t2B (ρ.v r) ρ Lc), ρ.v q < lev β) →
    ∀ u, PathLvAll M ρ r u → ¬ lt (ρ.v r) u = true →
    ∀ g', g' ≠ z → g' < psi (ρ.v q) z z → app (t2B (ρ.v r) ρ Lc) g' ∉ comps u (qnS M ρ r L q)

theorem QNNoCorner.toV {M : Mat} {ρ : Valn} {r L q : Nat} {Lc : List Nat} (h : QNNoCorner M ρ r L q Lc) :
    QNCornerV2 M ρ r L q Lc :=
  fun hB hβ u hu huV g' hg0 hg' hmem => absurd hmem (h hB hβ u hu huV g' hg0 hg')

theorem QNNoCorner.toF {M : Mat} {ρ : Valn} {r L q : Nat} {Lc : List Nat} (h : QNNoCorner M ρ r L q Lc) :
    QNCornerF2 M ρ r L q Lc :=
  fun hB hβ u huV u0 hu0 hle g' hg0 hg' hmem =>
    absurd (comps_mono hle hmem)
      (h hB hβ u0 hu0 (fun hlt => huV (lt_of_lt_of_le hlt hle)) g' hg0 hg')

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
  {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
  (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {Lc : List Nat} (hCL : CL M r = Lc ++ [q])
include hM hS I hlen hr hq hqr hCL

/-- **The summands of `B` are at least `Ω_{v(q)}`** (qn; `o_M(q) = Ω_{v(q)}` and the counted values do not increase). -/
theorem qn_B_ge : ∀ g ∈ summands (t2B (ρ.v r) ρ Lc), psi (ρ.v q) z z ≤ g := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hrq : r < q := par_lt M 0 q r hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hqM : q < M.length := by omega
  have hq' : par M 0 (r + L) = some (r + (q - r)) := by rw [show r + (q - r) = q by omega]; exact hq
  have hpq' : par M 0 (r + (q - r)) = some r := by rw [show r + (q - r) = q by omega]; exact hpq
  obtain ⟨_, _, _, TCLq, _⟩ := t2_qn_struct hX hJ hlen hr hq' (by omega) hpq'
  rw [show r + (q - r) = q by omega] at TCLq
  have hoq : ρ.o q = psi (ρ.v q) z z := by
    rw [o_cl_eq I.cons I.good hqM, TCLq]; rfl
  exact (leaf_M_side I hrM hCL hoq).1

/-- **No component of `s′` at the level `V` has the form `B + g′`** (`B ≠ 0`, `g′ ≠ 0`): `VSmallF` of `M` at the frame
`(r, Lc, q)` bounds the components of `v_M(q)` at the level `V` by `Ω_{v(q)}` or `B`. -/
theorem qn_no_corner_V (hB : t2B (ρ.v r) ρ Lc ≠ z) {g' : T} (hg0 : g' ≠ z) :
    app (t2B (ρ.v r) ρ Lc) g' ∉ comps (ρ.v r) (qnS M ρ r L q) := by
  intro hmem
  obtain ⟨hSot, hvq⟩ := qn_vq_eq hM hS I hlen hr hq hqr
  have hrM : r < M.length := by have := par_lt M 2 _ _ hr; omega
  have hVot := I.good.ot_v r hrM
  have hBge := qn_B_ge hM hS I hlen hr hq hqr hCL
  have hBΩ : psi (ρ.v q) z z ≤ t2B (ρ.v r) ρ Lc := by
    cases hBc : t2B (ρ.v r) ρ Lc with
    | z => exact absurd hBc hB
    | psi a b c =>
      have h1 := hBge (psi a b z) (by rw [hBc]; simp [summands])
      refine le_trans h1 ?_
      cases c with
      | z => exact le_refl _
      | psi => exact le_of_lt (T.psi_lt_psi.mpr (Or.inr (Or.inr ⟨rfl, rfl, T.z_lt_psi _ _ _⟩)))
  have hlt : t2B (ρ.v r) ρ Lc < app (t2B (ρ.v r) ρ Lc) g' := lt_app_left hB hg0
  have hvs := I.vs r hrM Lc q [] hCL
  unfold qnS at hmem
  rcases comps_add _ _ _ _ hmem with h | h
  · rw [comps_self_nil hVot] at h; simp at h
  · rcases comps_omega_succ hSot h with h' | h'
    · rcases hvs _ (by rw [hvq]; exact comps_add_right _ h' _) with h1 | h1
      · exact absurd (lt_of_lt_of_le (lt_of_le_of_lt hBΩ hlt) h1) (lt_irrefl _)
      · exact absurd (lt_of_lt_of_le hlt h1) (lt_irrefl _)
    · rcases hvs _ (by rw [hvq]; exact comps_add_right _ h' _) with h1 | h1
      · exact absurd (lt_of_lt_of_le (lt_trans (lt_of_le_of_lt hBΩ hlt) (lt_succ_self _)) h1) (lt_irrefl _)
      · exact absurd (lt_of_lt_of_le (lt_trans hlt (lt_succ_self _)) h1) (lt_irrefl _)

/-- **Where a component `B + g′` of `ω^S` exists, every summand of `B` has its level above `v(q)`**: a summand at
the level `v(q)` would make `B + g′` larger in size than `ω^S`. -/
theorem qn_corner_levels {u g' : T}
    (hmem : app (t2B (ρ.v r) ρ Lc) g' ∈ comps u
      (omega (sumN (one :: ((children M q).filter (fun d => decide (d < r + L))).map (bumpTerm M ρ q))))) :
    ∀ β ∈ summands (t2B (ρ.v r) ρ Lc), ρ.v q < lev β := by
  obtain ⟨hSot, hvq⟩ := qn_vq_eq hM hS I hlen hr hq hqr
  have hBge := qn_B_ge hM hS I hlen hr hq hqr hCL
  intro β hβ
  have s1 := size_comps hmem
  have s2 := size_summand_le hβ
  have s3 := size_omega_lt_add_succ hSot (ρ.v r)
  rw [← hvq] at s3
  rw [size_app] at s1
  have h1 := hBge _ hβ
  obtain ⟨a, y, rfl⟩ := G.mem_summands_form hβ
  simp only [lev_psi]
  simp only [size] at s2
  rcases (le_iff _ _).mp h1 with h | h
  · rcases psi_lt_psi_z_iff.mp h with h2 | ⟨h2, _⟩
    · exact h2
    · exfalso; rw [h2] at s3; omega
  · exfalso
    injection h with h2 _ _
    rw [h2] at s3; omega

/-- **`QNCornerV` from `QNCornerV2`.** -/
theorem qnCornerV_of2 (h : QNCornerV2 M ρ r L q Lc) : QNCornerV M ρ r L q Lc := by
  intro hB u hu huV g' hg0 hg' hmem
  have hmem0 := hmem
  unfold qnS at hmem
  rcases comps_add _ _ _ _ hmem with hc | hc
  · exact Or.inr ⟨_, hc, le_refl _⟩
  · rcases hu with hu | hu
    · subst hu
      exact absurd hmem0 (qn_no_corner_V hM hS I hlen hr hq hqr hCL hB hg0)
    · exact h hB (qn_corner_levels hM hS I hlen hr hq hqr hCL hc) u hu huV g' hg0 hg' hmem0

/-- **`QNCornerF` from `QNCornerF2`.** -/
theorem qnCornerF_of2 (h : QNCornerF2 M ρ r L q Lc) : QNCornerF M ρ r L q Lc := by
  intro hB u huV u0 hu0 hle g' hg0 hg' hmem
  have hmem0 := hmem
  unfold qnS at hmem
  rcases comps_add _ _ _ _ hmem with hc | hc
  · exact Or.inr (Or.inr ⟨_, hc, le_refl _⟩)
  · rcases hu0 with hu0 | hu0
    · -- `u0 = V ≤ u ≤ V`
      have huE : u = ρ.v r := le_antisymm (not_lt.mp huV) (hu0 ▸ hle)
      subst huE
      exact absurd hmem0 (qn_no_corner_V hM hS I hlen hr hq hqr hCL hB hg0)
    · exact h hB (qn_corner_levels hM hS I hlen hr hq hqr hCL hc) u huV u0 hu0 hle g' hg0 hg' hmem0

/-- **`T2VRAQNDom` from the residual `QNCornerV2`.** -/
theorem t2VRAQNDom_of_corner2 (h : QNCornerV2 M ρ r L q Lc) : T2VRAQNDom M ρ r L q Lc :=
  t2VRAQNDom_of_corner hM hS I hlen hr hq hqr hCL (qnCornerV_of2 hM hS I hlen hr hq hqr hCL h)

/-- **`T2SeedQNDomF` from the residuals `QNCornerF2` and `QNLowF`.** -/
theorem t2SeedQNDomF_of_res2 (hCor : QNCornerF2 M ρ r L q Lc) (hLow : QNLowF M ρ r L q Lc) :
    T2SeedQNDomF M ρ r L q Lc :=
  t2SeedQNDomF_of_res hM hS I hlen hr hq hqr hCL (qnCornerF_of2 hM hS I hlen hr hq hqr hCL hCor) hLow

end

/-! ## The forms of the top theorem -/

/-- **`hQNd` of `translation_order_res30`** from the residual `QNCornerV2` at the steps with `Lc ≠ []`. -/
theorem hQNd_of_corner2
    (hRes : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Lc ≠ [] → QNCornerV2 M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc) :=
  hQNd_of_corner (fun M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL hLc =>
    qnCornerV_of2 C.std C.ne (coreW C.S C.I) hlen hr hq hqr hCL (hRes M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL hLc))

/-- **The field `qnDomF` of `SeedVFResV3R21`** (in `hVF21` of `translation_order_res30`) from the residuals
`QNCornerF2` and `QNLowF`. -/
theorem qnDomF_of_res2
    (hCor : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → QNCornerF2 M ρ r L q Lc))
    (hLow : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → QNLowF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc) :=
  qnDomF_of_res (fun M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL =>
    qnCornerF_of2 C.std C.ne (coreW C.S C.I) hlen hr hq hqr hCL (hCor M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL))
    hLow

/-- **Both targets from `QNNoCorner` and `QNLowF`.** -/
theorem qn_targets_of_noCorner
    (hNo : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → QNNoCorner M ρ r L q Lc))
    (hLow : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → QNLowF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc) ∧
    T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc) :=
  ⟨hQNd_of_corner2 (fun M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL _ =>
      (hNo M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL).toV),
    qnDomF_of_res2 (fun M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL =>
      (hNo M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL).toF) hLow⟩

#print axioms qn_no_corner_V
#print axioms qn_corner_levels
#print axioms t2VRAQNDom_of_corner2
#print axioms t2SeedQNDomF_of_res2
#print axioms hQNd_of_corner2
#print axioms qnDomF_of_res2
#print axioms qn_targets_of_noCorner

end Ytosk.AQN
