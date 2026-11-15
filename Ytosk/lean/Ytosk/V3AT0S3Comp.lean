/-
**The sum-level fact of S3 at a weak drop, from the component form; the assembly of the `t = 0` inputs
（2026-11-16、agents/…/t0-seeds/s3-weak）。**

S3 の配置（`g = P_0(r)` は `p = P_0(g)` の bump の子）で `r` での落ち方が弱い（`o_τ(r) ◁ o_M(r)` でない）とき、
落とす補題の結論から `o_τ(r) = ψ_{w′}(0)`、`w′ = v_τ(r) < v_M(r)`（`po_lhd_or_weak2`）。
`o_M(r) = ψ_v(Y0 + 1)`、`omid = ψ_v(Y0)`（`o_r_omid`）なので、`w′` の成分（段 `u ≤ w′`）が `0` か `v_M(r)` の成分以下なら
`omid + o_τ(r) ◁ o_M(r)`（`lhd_sum_weak`、V3T0BadS3）。

- `T0S3CompW`（残り）: 弱い落ち方の `r` で、`v_τ(r)` の成分（段 `u ≤ v_τ(r)`）は `0` か `v_M(r)` の成分以下。
- `t0S3Sum_of_comp`: `StepCtx3` のもとで `T0S3CompW` から `T0S3Sum`。
- `hT0_of_comp`: `HDropInputsV3` と 5 つの残り（`T0S2CompW`・`T0SeedAbsGW`・`T0S3CompW`・`T0SeedAbsPW`・`T0AbsWeakRes4`）から
  `hSeeds` と `hAbsU`。
-/
import Ytosk.V3AT0S2Comp

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW Ytosk.WfT2X

set_option linter.unusedVariables false

/-- **Residual: the component form at a weak drop at `r`** in an S3 configuration: every component of `v_τ(r)`
at a level `u ≤ v_τ(r)` is `0` or below a component of `v_M(r)`. -/
def T0S3CompW (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ g pp, par M 0 r = some g → par M 0 g = some pp → entry M 1 pp ≠ 0 →
    entry M 2 pp ≠ 0 → col M g = bump M pp → ¬ Lhd z (τ.o r) (ρ.o r) →
    ∀ u, ¬ τ.v r < u → ∀ e ∈ comps u (τ.v r), ∃ d ∈ z :: comps u (ρ.v r), e ≤ d

/-- **`T0S3Sum` at a step** from the component form at the weak drop. -/
theorem t0S3Sum_of_comp {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
    (he1 : entry M 1 (r + L) = 0) (hW : T0S3CompW M ρ r L) : T0S3Sum M ρ r L := by
  intro τ hτ g pp hg hpg h1 h2 hjb hnl
  have S := C.S
  have I := C.I
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hx2 : entry M 2 (r + L) = 0 := S.r12 _ he1
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hrT : r < (M.take (r + L)).length := by rw [hlT]; omega
  have hag := agree_of_cons hτ I1.cons I1.rank
  have hτo : τ.o r = (drop1 M (r + L) rk).o r := (hag r hrT).1
  have hτv : τ.v r = (drop1 M (r + L) rk).v r := (hag r hrT).2
  have hcomp := hW τ hτ g pp hg hpg h1 h2 hjb hnl
  rw [hτv] at hcomp
  rw [hτo] at hnl ⊢
  have IC := coreC C.S C.I
  have hDC := t0DropF2_step C hlen hL hp he1
  -- a valuation of `M[2]`, for the context of the step
  have hRN := rk_N0 hlen hL hp (show 1 ≤ 2 by omega) S.r0p S.z2 hx2 (le_refl 2) I.rank
  have hCN := cons_of_rk hRN
  have K := t0NCtx2 IC hDC hlen hL hp he1 (le_refl 2) hCN
  have hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rk) i ∧ PV2 M ρ (drop1 M (r + L) rk) i := by
    have h' := hDC.po
    rwa [show M.length - 1 = r + L from by omega] at h'
  rcases po_lhd_or_weak2 IC.cons IC.good K.C1 (by omega) (by omega) (hdrop r (by omega)).1
      (hdrop r (by omega)).2 hg K.nz K.lt with hl | ⟨_, w', hw', hWk, _, _⟩
  · exact absurd hl hnl
  · obtain ⟨hor, hom⟩ := o_r_omid hlen hL hp (show 1 ≤ 2 by omega) S.r0p S.z2 S.sibDec S.z1c S.uat S.uab he1 hx2
      (le_refl 2) I.cons I.good
    -- `w′` is the subscript `v_τ(r)`
    obtain ⟨y1, hy1⟩ := o_psi_sub K.C1 hrT
    rw [sf_ot (K.GT.ot_v r hrT), hw'] at hy1
    simp only [psi.injEq] at hy1
    rw [← hy1.1] at hcomp
    have hot : isOT (ρ.o r) = true := I.good.ot_o r (by omega)
    rw [hor] at hot
    rw [hw', hom, hor]
    exact lhd_sum_weak (isOT_arg hot) hWk.1 hcomp

/-- **Both `t = 0` inputs `hSeeds` and `hAbsU` of `translation_order_res30`** from the drop inputs and five
residuals: the component forms at the weak child (S2) and at the weak drop (S3), the absorption at the two seed
columns where the drop side fails, and the absorption residual in the form with the bad shape of `M`. -/
theorem hT0_of_comp (hDI : HDropInputsV3)
    (h2c : T0AtV3 (fun M ρ r L => T0S2CompW M ρ r L)) (h2a : T0AtV3 (fun M ρ r L => T0SeedAbsGW M ρ r L))
    (h3c : T0AtV3 (fun M ρ r L => T0S3CompW M ρ r L)) (h3a : T0AtV3 (fun M ρ r L => T0SeedAbsPW M ρ r L))
    (hw : T0AtV3 (fun M ρ r L => T0AbsWeakRes4 M ρ r L)) :
    T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ) ∧
    T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ) := by
  have hS := hSeeds_of_comp hDI h2c h2a
    (fun M ρ rk C r L hlen hL hp he1 => t0S3Sum_of_comp C hlen hL hp he1 (h3c M ρ rk C r L hlen hL hp he1)) h3a
  exact ⟨hS, hAbsU_of_seeds_weak2 hDI hS
    (fun M ρ rk C r L hlen hL hp he1 => t0AbsWeakRes2_of3 C hlen hL hp he1
      (t0AbsWeakRes3_of4 C hlen hL hp he1 (hw M ρ rk C r L hlen hL hp he1)))⟩

end Ytosk.AT0

#print axioms Ytosk.AT0.t0S3Sum_of_comp
#print axioms Ytosk.AT0.hT0_of_comp
