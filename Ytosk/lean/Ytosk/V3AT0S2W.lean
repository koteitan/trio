/-
**The sum-level fact of S2 outside the weak children（2026-11-15、agents/…/t0-seeds）。**

`T0S2Sum`（`ω^{G0} + ω^{G0′} ◁ ω^{G0+1}`、`G0`・`G0′` は `T = M.take x` での `r` の子の `o` の和、`ρ`・`τ`）を、
落とす補題の入力 `ws`（`BumpWeakSrcB2`、`HDropInputsV3` の欄）を使って、`r` の子の `v` が弱く変わる場合だけに減らす。

- `lhd_app_of_lhd`（項）: `O ◁ X`、`O′ ◁ X`、`O′ ≤ O`、`O + O < X` なら `O + O′ ◁ X`。
- `s2Sum_of_brel`（項）: `BRelS G0′ (G0 + 1)` と `G0′ ≤ G0` から和の段の事実。
- `T0S2SumW`（残り）: `r` の子 `k < x` で `o_τ(k) ≠ o_ρ(k)` かつ `v_τ(k) ⊴ v_ρ(k)` でないものがあるときの和の段の事実。
- `t0S2Sum_of_W`: `StepCtx3`・`DropInputsV3`・`T0S2SumW` から `T0S2Sum`（`g_levelB2`、WfSdP2）。
- `hSeeds_of_sumsW`: `HDropInputsV3` と 4 つの残り（`T0S2SumW`・`T0SeedAbsG`・`T0S3Sum`・`T0SeedAbsP`）から `hSeeds`。
-/
import Ytosk.V3AT0S23
import Ytosk.WfSdP2
import Ytosk.V3DropV3

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **`◁` of a sum from `◁` of its two parts** (`O′ ≤ O`). -/
theorem lhd_app_of_lhd {O O' X : T} (hO : Lhd z O X) (hO' : Lhd z O' X) (hle : O' ≤ O)
    (hlt : app O O < X) : Lhd z (app O O') X := by
  have h1 : O ≤ app O O' := le_app_self _ _
  refine ⟨lt_of_le_of_lt (app_le_app_left _ hle) hlt, fun u c hc1 hc2 g hg => ?_⟩
  rw [comps_app] at hg
  rcases List.mem_append.mp hg with h | h
  · exact hO.2 u c (lt_of_le_of_lt h1 hc1) hc2 g h
  · exact hO'.2 u c (lt_of_le_of_lt (le_trans hle h1) hc1) hc2 g h

/-- **The sum-level fact of S2 from the strong relation of the sums** `G0′`, `G0 + 1`. -/
theorem s2Sum_of_brel {G0 G0' : T} (hG0 : isOT G0 = true) (hG0' : isOT G0' = true) (hle : G0' ≤ G0)
    (hB : BRelS G0' (app G0 one)) :
    Lhd z (app (omega G0) (omega G0')) (omega (app G0 one)) := by
  have hXot : isOT (app G0 one) = true := by have := isOT_succ hG0; simpa [succ] using this
  have hOX : omega G0 < omega (app G0 one) := omega_lt_omega hG0 hXot (lt_app_one G0)
  have hO'O : omega G0' ≤ omega G0 := omega_le_omega hG0' hG0 hle
  have hO' : Lhd z (omega G0') (omega (app G0 one)) :=
    lhd_of_lhdE_lt (brelS_lhdE (brelS_omega hG0' hXot hB)) (lt_of_le_of_lt hO'O hOX)
  obtain ⟨sO, bO, hOf, hXf⟩ := omega_succ_form hG0
  have hO : Lhd z (omega G0) (omega (app G0 one)) := by
    have := lhd_mulT (η := z) (a := sO) (b' := bO) 1
    rw [hOf, hXf]
    simpa [mulT, app_z_right] using this
  have hlt : app (omega G0) (omega G0) < omega (app G0 one) := by
    have := (lhd_mulT (η := z) (a := sO) (b' := bO) 2).1
    rw [hOf, hXf]
    simpa [mulT, app_z_right] using this
  exact lhd_app_of_lhd hO hO' hO'O hlt

/-- **Residual: the sum-level fact of S2 when a child of `r` changes weakly**: `r` is the bump child of `g`, and some
child `k < x` of `r` has `o_τ(k) ≠ o_ρ(k)` and not `v_τ(k) ⊴ v_ρ(k)`. -/
def T0S2SumW (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ g, par M 0 r = some g → col M r = bump M g → entry M 1 g ≠ 0 →
    entry M 2 g ≠ 0 →
    (∃ k ∈ children M r, k < r + L ∧ τ.o k ≠ ρ.o k ∧ ¬ LhdE (τ.v k) (ρ.v k)) →
    Lhd z (app (omega (sumN ((children (M.take (r + L)) r).map ρ.o)))
      (omega (sumN ((children (M.take (r + L)) r).map τ.o))))
      (omega (app (sumN ((children (M.take (r + L)) r).map ρ.o)) one))

/-- **`T0S2Sum` at a step** from the drop inputs and the weak-child residual. -/
theorem t0S2Sum_of_W {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
    (he1 : entry M 1 (r + L) = 0) (R : DropInputsV3 M ρ rk) (hW : T0S2SumW M ρ r L) :
    T0S2Sum M ρ r L := by
  intro τ hτ g hg hjb h1 h2
  have S := C.S
  have I := C.I
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hx2 : entry M 2 (r + L) = 0 := S.r12 _ he1
  have hgr : g < r := par_lt M 0 r g hg
  have hrc : r ∈ children M g := mem_children_iff.mpr ⟨by omega, hg⟩
  have hxr : r + L ∈ children M r := mem_children_iff.mpr ⟨by omega, hp⟩
  have hD := C.drop (show 2 ≤ M.length from by omega)
  have hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rk) i ∧ PV2 M ρ (drop1 M (r + L) rk) i := by
    have h := hD.1
    rwa [show M.length - 1 = r + L from by omega] at h
  have hws : BumpWeakSrcB2 M (r + L) ρ (drop1 M (r + L) rk) := by
    have h := R.ws
    rwa [show M.length - 1 = r + L from by omega] at h
  -- the valuation `τ` agrees with the canonical drop on `M.take x`
  have hag := agree_of_cons I1.cons hτ I1.rank
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hτo : ∀ k, k < r + L → τ.o k = (drop1 M (r + L) rk).o k := fun k hk =>
    ((hag k (by rw [hlT]; exact hk)).1).symm
  have hτv : ∀ k, k < r + L → τ.v k = (drop1 M (r + L) rk).v k := fun k hk =>
    ((hag k (by rw [hlT]; exact hk)).2).symm
  have hmapτ : (children (M.take (r + L)) r).map τ.o =
      (children (M.take (r + L)) r).map (drop1 M (r + L) rk).o := by
    apply List.map_congr_left
    intro k hk
    exact hτo k (by have := (mem_children hk).2; rw [hlT] at this; exact this)
  set G0 := sumN ((children (M.take (r + L)) r).map ρ.o) with hG0
  have hG0ot : isOT G0 = true := isOT_sumN _ (fun t ht => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    rw [children_take, List.mem_filter] at hc
    exact I.good.ot_o c (mem_children hc.1).2)
  have hG0'ot : isOT (sumN ((children (M.take (r + L)) r).map (drop1 M (r + L) rk).o)) = true :=
    isOT_sumN _ (fun t ht => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
      exact I1.good.ot_o c (mem_children hc).2)
  have hsumM : sumN ((children M r).map ρ.o) = app G0 one := by
    rw [children_split_x (x := r + L) hlen hxr, List.map_append, List.map_singleton,
      o_x_one hlen hL hp (by omega : 1 ≤ 2) S.r0p S.z2 S.sibDec S.z1c S.uat S.uab he1 hx2 (le_refl 2)
        I.cons I.good, sumN_snoc,
      ← children_take, ← hG0, sf_ot (isOT_add hG0ot rfl), add_one_eq_app]
  obtain ⟨_, hcase⟩ := g_levelB2 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab I.cons I.good I1.cons I1.rank
    I.kd hws h1 h2 hrc hjb (fun k _ hk => hdrop k hk)
  rw [hmapτ]
  rcases hcase with hB | ⟨_, k, hk, w, y, hw, hok, hkc⟩
  · rw [hsumM] at hB
    exact s2Sum_of_brel hG0ot hG0'ot (g0le_of_po2 I.good I1.good hdrop) hB
  · rcases hkc with ⟨hkx, _⟩ | ⟨hkx, hne, hnl⟩
    · exfalso
      rw [hkx, o_x_one hlen hL hp (by omega : 1 ≤ 2) S.r0p S.z2 S.sibDec S.z1c S.uat S.uab he1 hx2 (le_refl 2)
        I.cons I.good] at hok
      unfold one at hok
      simp only [psi.injEq] at hok
      exact hw hok.1.symm
    · have h := hW τ hτ g hg hjb h1 h2 ⟨k, hk, hkx, by rw [hτo k hkx]; exact hne, by rw [hτv k hkx]; exact hnl⟩
      rw [hmapτ] at h
      exact h

/-- **The hypothesis `hSeeds` of `translation_order_res30`** from the drop inputs and four residuals. -/
theorem hSeeds_of_sumsW (hDI : HDropInputsV3)
    (h2w : T0AtV3 (fun M ρ r L => T0S2SumW M ρ r L)) (h2a : T0AtV3 (fun M ρ r L => T0SeedAbsG M ρ r L))
    (h3s : T0AtV3 (fun M ρ r L => T0S3Sum M ρ r L)) (h3a : T0AtV3 (fun M ρ r L => T0SeedAbsP M ρ r L)) :
    T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ) :=
  hSeeds_of_sums
    (fun M ρ rk C r L hlen hL hp he1 => t0S2Sum_of_W C hlen hL hp he1
      (hDI M ρ rk C.std C.ne (by omega) C.I) (h2w M ρ rk C r L hlen hL hp he1))
    h2a h3s h3a

end Ytosk.AT0

#print axioms Ytosk.AT0.s2Sum_of_brel
#print axioms Ytosk.AT0.t0S2Sum_of_W
#print axioms Ytosk.AT0.hSeeds_of_sumsW
