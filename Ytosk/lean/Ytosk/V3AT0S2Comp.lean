/-
**The sum-level fact of S2 at a weakly changed child, from the component form
（2026-11-16、agents/…/t0-seeds/s2-weak）。**

S2 の配置（`r` は `g` の bump の子）で、`r` の子 `k < x` が `M.take x` で弱く変わる（`o_τ(k) ≠ o_M(k)`、`v_τ(k) ⊴ v_M(k)` でない）とき:
- `k` は `M.take x` での `r` の最後の子で、それより前の子の `o` は変わらない（`o_same_before_e2`）。
- `v(k)` が変わるので `k` は数える子を持たず（`chg_struct`）、`o_τ(k) = ψ_{w′}(0)`、`o_M(k) = ψ_v(0)`（`w′ = v_τ(k) < v = v_M(k)`）。
- だから `G0 = A + ψ_v(0)`、`G0′ = A + ψ_{w′}(0)`（`A` = 前の子の `o` の和）。

項の補題 `lhd_sum_omega_weak`: `w′` の成分（段 `u ≤ w′`）が `0` か `v` の成分以下なら
`ω^{A + ψ_v(0)} + ω^{A + ψ_{w′}(0)} ◁ ω^{A + ψ_v(0) + 1}`。
`lhd_sum_dom`（V3T0BadS2）に、`ω^X` の成分についての上からの評価 `comps_omega_le`
（`ω^X = ψ_s(Y)` の成分は `Y` か `X` の成分）と下からの評価 `dom_comps_omega`（V3OmegaComps）を渡す。

- `T0S2CompW`（残り）: 弱く変わる子 `k` で、`v_τ(k)` の成分（段 `u ≤ v_τ(k)`）は `0` か `v_M(k)` の成分以下。
- `t0S2SumW_of_comp`: `StepCtx3` のもとで `T0S2CompW` から `T0S2SumW`。
- `hSeeds_of_comp`: `HDropInputsV3`・`T0S2CompW`・`T0SeedAbsGW`・`T0S3Sum`・`T0SeedAbsPW` から `hSeeds`。
-/
import Ytosk.V3AT0AbsShape
import Ytosk.V3OmegaComps
import Ytosk.V3AQNTerm
import Ytosk.V3T0BadS2
import Ytosk.V3T0BadS3
import Ytosk.V3HUAC

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW Ytosk.WfT2X

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## 項の補題 -/

/-- The components of the leading part of a split are components of the term. -/
theorem comps_split_fst (u t : T) : ∀ (b : T) {g : T}, g ∈ comps u (split b t).1 → g ∈ comps u b
  | z, g, h => by simp [split, comps] at h
  | psi a x c, g, h => by
    by_cases hlt : lt (psi a x z) t = true
    · have e : (split (psi a x c) t).1 = z := by simp [split, hlt]
      rw [e] at h; simp [comps] at h
    · have e : (split (psi a x c) t).1 = psi a x (split c t).1 := by simp [split, hlt]
      rw [e] at h
      simp only [comps, List.mem_append] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (comps_split_fst u t c h)

/-- **The components of `ω^X` from above**: with `ω^X = ψ_s(Y)`, a component of `ω^X` is `Y` or a component
of `X`. -/
theorem comps_omega_le {X : T} (hX : isOT X = true) {u e : T} (he : e ∈ comps u (omega X)) :
    (∃ s Y, omega X = psi s Y z ∧ e = Y) ∨ e ∈ comps u X := by
  by_cases hE : X < E0
  · rw [omega_small hE] at he ⊢
    have hc : comps u (psi z X z) = if lt z u = true then [] else X :: comps u X := by
      simp [comps]
    rw [hc] at he
    by_cases hu : lt z u = true
    · rw [if_pos hu] at he; simp at he
    · rw [if_neg hu] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inl ⟨z, _, rfl, rfl⟩
      · exact Or.inr he
  · cases X with
    | z => exact absurd (by unfold E0; exact z_lt_psi _ _ _) hE
    | psi s b c =>
      rw [omega_big hX hE] at he ⊢
      have hc : ∀ Y : T, comps u (psi s Y z) = if lt s u = true then [] else Y :: (comps u Y ++ comps u s) := by
        intro Y; simp [comps]
      rw [hc] at he
      by_cases hsu : lt s u = true
      · rw [if_pos hsu] at he; simp at he
      · rw [if_neg hsu] at he
        have hXc : ∀ g, (g ∈ comps u b ∨ g ∈ comps u s ∨ g ∈ comps u c) → g ∈ comps u (psi s b c) := by
          intro g hg
          simp only [comps, List.mem_append, if_neg hsu, List.mem_cons]
          tauto
        rcases List.mem_cons.mp he with rfl | he
        · exact Or.inl ⟨s, _, rfl, rfl⟩
        · right
          rcases List.mem_append.mp he with he | he
          · rw [comps_app] at he
            rcases List.mem_append.mp he with he | he
            · exact hXc e (Or.inl (comps_split_fst u _ b he))
            · by_cases hlo : (split b (psi (succ s) z z)).2 = z
              · rw [if_pos hlo] at he
                exact hXc e (Or.inr (Or.inr he))
              · rw [if_neg hlo] at he
                exact he
          · exact hXc e (Or.inr (Or.inl he))

/-- **The sum-level fact with a weak last leaf under `ω^`**: `ω^{A + ψ_v(0)} + ω^{A + ψ_{w′}(0)} ◁ ω^{A + ψ_v(0) + 1}`
when `w′ < v`, `1 ≤ w′`, and every component of `w′` at a level `u ≤ w′` is `0` or below a component of `v`. -/
theorem lhd_sum_omega_weak {A w' v : T} (hG0 : isOT (app A (psi v z z)) = true)
    (hG0' : isOT (app A (psi w' z z)) = true) (hw : w' < v) (h1 : one ≤ w')
    (hdom : ∀ u, ¬ w' < u → ∀ g ∈ comps u w', ∃ d ∈ z :: comps u v, g ≤ d) :
    Lhd z (app (omega (app A (psi v z z))) (omega (app A (psi w' z z))))
      (omega (app (app A (psi v z z)) one)) := by
  have hlt0 : app A (psi w' z z) < app A (psi v z z) :=
    app_lt_app_left A (psi_lt_psi_z_iff.mpr (Or.inl hw))
  obtain ⟨sO, bO, hOf, hXf⟩ := AQN.omega_succ_form hG0
  have hXot : isOT (app (app A (psi v z z)) one) = true := by
    have := isOT_succ hG0; simpa [succ] using this
  have hXf' : omega (app (app A (psi v z z)) one) = psi sO (app bO one) z := by simpa [succ] using hXf
  have hXs := (single_omega hXot).1
  rw [hXf'] at hXs
  rw [hOf, hXf']
  have hlt : omega (app A (psi w' z z)) < psi sO bO z := by
    rw [← hOf]; exact omega_lt_omega hG0' hG0 hlt0
  apply lhd_sum_dom (isOT_arg hXs) (single_omega hG0').2 hlt
  intro u e he
  -- the components of `G0` are dominated
  have hfromG0 : ∀ g, g ∈ comps u (app A (psi v z z)) →
      ∃ d ∈ z :: bO :: (comps u bO ++ comps u sO), g ≤ d := by
    intro g hg
    obtain ⟨d, hd, hgd⟩ := OmegaComps.dom_comps_omega hG0 u g hg
    rw [hOf] at hd
    rcases List.mem_append.mp hd with hd | hd
    · refine ⟨d, ?_, hgd⟩
      have hc : comps u (psi sO bO z) = if lt sO u = true then [] else bO :: (comps u bO ++ comps u sO) := by
        simp [comps]
      rw [hc] at hd
      by_cases hsu : lt sO u = true
      · rw [if_pos hsu] at hd; simp at hd
      · rw [if_neg hsu] at hd
        exact List.mem_cons_of_mem _ hd
    · simp only [List.mem_singleton] at hd
      rw [hd] at hgd
      exact ⟨z, by simp, hgd⟩
  rcases comps_omega_le hG0' he with ⟨s, Y, hform, rfl⟩ | he
  · -- the argument of `ω^{G0′}`
    rw [hform] at hlt
    by_cases hA : A = z
    · subst hA
      have hw0 : w' ≠ z := by
        intro h0; rw [h0] at h1
        exact absurd h1 (by decide)
      have hom : omega (psi w' z z) = psi w' z z := omega_psi_zz hw0 (by simpa [app] using hG0')
      have hform' : psi w' z z = psi s e z := by
        have : omega (app z (psi w' z z)) = psi w' z z := by simpa [app] using hom
        rw [← this]; exact hform
      simp only [psi.injEq] at hform'
      exact ⟨z, by simp, by rw [← hform'.2.1]⟩
    · have hs : s = sO := by
        have e1 : lev (omega (app A (psi w' z z))) = lev A := by
          rw [OmegaComps.lev_omega_eq, lev_app _ hA]
        have e2 : lev (omega (app A (psi v z z))) = lev A := by
          rw [OmegaComps.lev_omega_eq, lev_app _ hA]
        rw [hform] at e1
        rw [hOf] at e2
        have e1' : s = lev A := e1
        have e2' : sO = lev A := e2
        rw [e1', e2']
      rw [hs] at hlt
      rcases psi_lt_psi_z_iff.mp hlt with h | ⟨_, h⟩
      · exact absurd h (lt_irrefl' _)
      · exact ⟨bO, by simp, le_of_lt h⟩
  · rw [comps_app] at he
    rcases List.mem_append.mp he with he | he
    · exact hfromG0 e (by rw [comps_app]; exact List.mem_append_left _ he)
    · have hc : comps u (psi w' z z) = if lt w' u = true then [] else z :: comps u w' := by simp [comps]
      rw [hc] at he
      by_cases hwu : lt w' u = true
      · rw [if_pos hwu] at he; simp at he
      · rw [if_neg hwu] at he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨z, by simp, le_refl _⟩
        · obtain ⟨d, hd, hed⟩ := hdom u hwu e he
          rcases List.mem_cons.mp hd with rfl | hd
          · exact ⟨z, by simp, hed⟩
          · have hvu : ¬ lt v u = true := fun h => hwu (lt_trans hw h)
            have hdG : d ∈ comps u (app A (psi v z z)) := by
              rw [comps_app]; apply List.mem_append_right
              have hc' : comps u (psi v z z) = if lt v u = true then [] else z :: comps u v := by simp [comps]
              rw [hc', if_neg hvu]
              exact List.mem_cons_of_mem _ hd
            obtain ⟨d', hd', hdd'⟩ := hfromG0 d hdG
            exact ⟨d', hd', le_trans hed hdd'⟩

/-! ## 行列の側 -/

/-- **Residual: the component form at a weakly changed child of `r`** in an S2 configuration: every component of
`v_τ(k)` at a level `u ≤ v_τ(k)` is `0` or below a component of `v_M(k)`. -/
def T0S2CompW (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ g, par M 0 r = some g → col M r = bump M g → entry M 1 g ≠ 0 →
    entry M 2 g ≠ 0 → ∀ k ∈ children M r, k < r + L → τ.o k ≠ ρ.o k → ¬ LhdE (τ.v k) (ρ.v k) →
      ∀ u, ¬ τ.v k < u → ∀ e ∈ comps u (τ.v k), ∃ d ∈ z :: comps u (ρ.v k), e ≤ d

/-- **`T0S2SumW` at a step** from the component form at the weakly changed child. -/
theorem t0S2SumW_of_comp {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
    (he1 : entry M 1 (r + L) = 0) (hW : T0S2CompW M ρ r L) : T0S2SumW M ρ r L := by
  intro τ hτ g hg hjb h1 h2 ⟨k, hk, hkx, hok, hvk⟩
  have S := C.S
  have I := C.I
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hx : r + L + 1 = M.length := hlen
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hag := agree_of_cons hτ I1.cons I1.rank
  have hcomp := hW τ hτ g hg hjb h1 h2 k hk hkx hok hvk
  have hto : ∀ c, c < r + L → τ.o c = (drop1 M (r + L) rk).o c := fun c hc =>
    (hag c (by rw [hlT]; exact hc)).1
  have htv : ∀ c, c < r + L → τ.v c = (drop1 M (r + L) rk).v c := fun c hc =>
    (hag c (by rw [hlT]; exact hc)).2
  rw [hto k hkx] at hok
  rw [htv k hkx] at hvk hcomp
  have hmapτ : (children (M.take (r + L)) r).map τ.o =
      (children (M.take (r + L)) r).map (drop1 M (r + L) rk).o := by
    apply List.map_congr_left
    intro c hc
    exact hto c (by have := (mem_children hc).2; rw [hlT] at this; exact this)
  rw [hmapτ]
  have hC1 := I1.cons
  have hGT := I1.good
  have hRk1 := I1.rank
  have hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rk) i ∧ PV2 M ρ (drop1 M (r + L) rk) i := by
    have h := (t0DropF2_step C hlen hL hp he1).po
    rwa [show M.length - 1 = r + L by omega] at h
  have hr2 : entry M 2 r ≠ 0 := by rw [e2_of_col hjb]; decide
  have hgr : g < r := par_lt M 0 r g hg
  have hrg : r ∈ children M g := mem_children_iff.mpr ⟨by omega, hg⟩
  have hxr : r + L ∈ children M r := mem_children_iff.mpr ⟨by omega, hp⟩
  have hrk : r < k := (mem_children hk).1
  have hkT : k ∈ children (M.take (r + L)) r := by
    rw [children_take, List.mem_filter]; exact ⟨hk, by simpa using hkx⟩
  -- `k` is the last child of `r` in `M.take x`
  obtain ⟨K, d, hK⟩ : ∃ K d, children (M.take (r + L)) r = K ++ [d] := by
    rcases nil_or_snoc (children (M.take (r + L)) r) with he | ⟨K, d, he⟩
    · rw [he] at hkT; simp at hkT
    · exact ⟨K, d, he⟩
  have hsT := children_sorted (M.take (r + L)) r
  rw [hK] at hsT
  have hKlt : ∀ c ∈ K, c < d := fun c hc => (List.pairwise_append.mp hsT).2.2 c hc d (by simp)
  have hdT : d ∈ children (M.take (r + L)) r := by rw [hK]; simp
  have hprefix : ∀ c ∈ K, (drop1 M (r + L) rk).o c = ρ.o c := fun c hc =>
    o_same_before_e2 hx S.r0p S.z2 S.sibDec S.z1c S.uat S.uab I.cons I.good hC1 hRk1 hr2
      (by rw [hK]; exact List.mem_append_left _ hc) hdT (hKlt c hc)
  have hkd : k = d := by
    rw [hK] at hkT
    rcases List.mem_append.mp hkT with h | h
    · exact absurd (hprefix k h) hok
    · simpa using h
  subst hkd
  have hkM : k < M.length := by omega
  have hkTl : k < (M.take (r + L)).length := by rw [hlT]; exact hkx
  -- the weak route at `k`
  have hWk : WkVA ((drop1 M (r + L) rk).v k) (ρ.v k) := by
    rcases (hdrop k hkx).2.1 with h | h
    · exact absurd h hvk
    · exact h.1
  -- `v(k)` changes: `k` has no counted child
  have hvne : (drop1 M (r + L) rk).v k ≠ ρ.v k := fun h => hvk (Or.inl h)
  have hoff := chg_off hx I.cons I.good hC1 hRk1
  have hCv : ChgX M (r + L) false k := by
    by_contra hn; exact hvne ((hoff k hkx).2 hn)
  have hTop := (chg_struct hx S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hCv).1 rfl hkx
  have hleafT : (drop1 M (r + L) rk).o k = psi ((drop1 M (r + L) rk).v k) z z :=
    o_of_no_counted hC1 hkTl (hGT.ot_v k hkTl) hTop.2.1
  have hnoM : ∀ c ∈ children M k, ¬ Counted M k c := by
    intro c hc hcnt
    have hkc := (mem_children hc).1
    have hcl := (mem_children hc).2
    have hcx : c ≠ r + L := by
      intro h
      rw [h] at hc
      have := (mem_children_iff.mp hc).2
      rw [hp] at this
      have := Option.some.inj this
      omega
    have hcx' : c < r + L := by omega
    have hcT : c ∈ children (M.take (r + L)) k := by
      rw [children_take, List.mem_filter]; exact ⟨hc, by simpa using hcx'⟩
    have hxc : r + L ∉ children M c := by
      intro hxc
      have := (mem_children_iff.mp hxc).2
      rw [hp] at this
      have := Option.some.inj this
      omega
    exact hTop.2.1 c hcT (cnt_take_of_M hx hkx hcx' hxc hcnt)
  have hleafM : ρ.o k = psi (ρ.v k) z z := o_of_no_counted I.cons hkM (I.good.ot_v k hkM) hnoM
  -- the two sums
  have hfull : children M r = (K ++ [k]) ++ [r + L] := by
    rw [children_split_x hx hxr, ← children_take, hK]
  have hpd : (K.map ρ.o ++ [ρ.o k]).Pairwise (fun a b => b ≤ a) := by
    have h := I.kd g h1 h2 r hrg hjb
    rw [hfull, List.map_append, List.map_append, List.map_singleton, List.map_singleton] at h
    exact (List.pairwise_append.mp h).1
  have hs : ∀ t ∈ K.map ρ.o ++ [ρ.o k], Single t := by
    intro t ht
    have ht' : t ∈ (children M r).map ρ.o := by
      rw [hfull, List.map_append, List.map_append, List.map_singleton]
      exact List.mem_append_left _ ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht'
    exact single_o I.cons I.good (mem_children hi).2
  have hs' : Single ((drop1 M (r + L) rk).o k) := single_o hC1 hGT hkTl
  have hle : (drop1 M (r + L) rk).o k ≤ ρ.o k := (hdrop k hkx).1.le
  have hpd' : (K.map ρ.o ++ [(drop1 M (r + L) rk).o k]).Pairwise (fun a b => b ≤ a) := by
    obtain ⟨hpl, _, hcross⟩ := List.pairwise_append.mp hpd
    refine List.pairwise_append.mpr ⟨hpl, by simp, fun a ha t ht => ?_⟩
    simp only [List.mem_singleton] at ht
    subst ht
    exact le_trans hle (hcross a ha _ (by simp))
  have hsnew : ∀ t ∈ K.map ρ.o ++ [(drop1 M (r + L) rk).o k], Single t := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hs t (List.mem_append_left _ ht)
    · simp only [List.mem_singleton] at ht
      subst ht
      exact hs'
  have hmapK : K.map (drop1 M (r + L) rk).o = K.map ρ.o := List.map_congr_left hprefix
  have hot : isOT (app (sumN (K.map ρ.o)) (psi (ρ.v k) z z)) = true := by
    rw [← hleafM, ← sumN_snoc_dec hs hpd]; exact isOT_sumN _ (fun t ht => (hs t ht).1)
  have hot' : isOT (app (sumN (K.map ρ.o)) (psi ((drop1 M (r + L) rk).v k) z z)) = true := by
    rw [← hleafT, ← sumN_snoc_dec hsnew hpd']; exact isOT_sumN _ (fun t ht => (hsnew t ht).1)
  rw [hK, List.map_append, List.map_append, List.map_singleton, List.map_singleton, hmapK,
    sumN_snoc_dec hs hpd, sumN_snoc_dec hsnew hpd', hleafT, hleafM]
  exact lhd_sum_omega_weak hot hot' hWk.1 hWk.2.1 hcomp

/-- **`hSeeds`** from the drop inputs, the component form at a weakly changed child (S2), the sum-level fact of
S3 in the weak case, and the absorption at the two seed columns where the drop side fails. -/
theorem hSeeds_of_comp (hDI : HDropInputsV3)
    (h2c : T0AtV3 (fun M ρ r L => T0S2CompW M ρ r L)) (h2a : T0AtV3 (fun M ρ r L => T0SeedAbsGW M ρ r L))
    (h3s : T0AtV3 (fun M ρ r L => T0S3Sum M ρ r L)) (h3a : T0AtV3 (fun M ρ r L => T0SeedAbsPW M ρ r L)) :
    T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ) :=
  hSeeds_of_weak hDI
    (fun M ρ rk C r L hlen hL hp he1 => t0S2SumW_of_comp C hlen hL hp he1 (h2c M ρ rk C r L hlen hL hp he1))
    h2a h3s h3a

end Ytosk.AT0

#print axioms Ytosk.AT0.comps_omega_le
#print axioms Ytosk.AT0.lhd_sum_omega_weak
#print axioms Ytosk.AT0.t0S2SumW_of_comp
#print axioms Ytosk.AT0.hSeeds_of_comp
