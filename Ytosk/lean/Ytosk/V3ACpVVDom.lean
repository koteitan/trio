/-
**t = 2: `VDomU` restricted to the absorbed summands of `V′` at the base of a descent (agent CpV, 2026-11-15).**

`VDomU V V′ a Lv u`: every component `g` of `V′` at the level `u` is `≤ Ω_{f(a)}`, `≤ σ B` or below a component of
`f(a) = V′ + σ(a − V)`.

Term facts (no matrix), for standard `V < V′`, `u ≤ V`, standard `a`:
- `vdu_step`: if the head of `a − V` has a subscript `s₀ > V`, then `Ω_{f(s₀)} ≤ Ω_{f(a)}` and the components of
  `f(s₀)` are components of `f(a)` (`f(s₀)` is the subscript of a summand of `f(a)`). So a bound at `s₀` gives the
  bound at `a`.
- `vdu_base`: if `a − V = 0` or its head `h = ψ_s(y)` has `s ≤ V`, then `f(a) = V′ + (a − V)` and a summand `q` of
  `V′` is kept in `f(a)` or absorbed (`q < h`). The components of an absorbed `q` are below components of `f(a)`
  when `s ≤ u` (no components, or the same subscript `s = u` and standard form), and when `s = V` and `q` is a
  summand of `V` (they are components of the subscript `V` of `h`).
- `desc V n a`: replace `a` by `s₀` while the head of `a − V` has a subscript `s₀ > V`.
- `vdu_desc`: a component of `V′` is `≤ Ω_{f(a)}`, below a component of `f(a)`, or it belongs to a summand `q`
  with `AbsBase V V′ u a* q`, `a* = desc V (size a) a`: `q` absorbed at the base, `u < s`, and not (`s = V` and `q` a
  summand of `V`).

The residual `VDomUR` is `VDomU` asked only for the components of the summands `q` with `AbsBase`
(`vDomU_of_R`, and conversely `vDomUR_of_vDomU`).
`t2VRAK_VDomU_of_R`: the hypothesis `hVD` of `translation_order_res30` from the residual at the copy frames.
-/
import Ytosk.V3KAG2Prefix

namespace Ytosk.ACpV

open T Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **The descent**: while the head of `a − V` has a subscript `s₀ > V`, replace `a` by `s₀`. -/
def desc (V : T) : Nat → T → T
  | 0, a => a
  | n + 1, a => if lt V (lev (sub a V)) = true then desc V n (lev (sub a V)) else a

theorem size_lev_lt {t : T} (h : t ≠ z) : size (lev t) < size t := by
  cases t with
  | z => exact absurd rfl h
  | psi a b c => simp [size]; omega

/-- The subscript of the head of `a − V` is below `a`. -/
theorem lev_sub_lt {a V s0 y0 c0 : T} (ha : isOT a = true) (hA : sub a V = psi s0 y0 c0) : s0 < a := by
  obtain ⟨Q, hQ⟩ := sub_suffix a V
  have hmem : psi s0 y0 z ∈ summands a := by
    rw [hQ, hA, summands_app]; simp [summands]
  have h1 : psi s0 y0 z ≤ a := le_trans (summands_le_head ha _ hmem) (Ytosk.head_le_self a)
  have h2 : s0 < psi s0 z z := lt_Om_self s0
  have h3 : psi s0 z z ≤ psi s0 y0 z := by
    cases y0 with
    | z => exact le_refl _
    | psi a' b' c' => exact psi_le_psi_of (Or.inr ⟨rfl, Or.inl (T.z_lt_psi _ _ _)⟩)
  exact lt_of_lt_of_le h2 (le_trans h3 h1)

/-- **The step of the descent**, for one term `g`. -/
theorem vdu_step {V V' u a g : T} (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V')
    (ha : isOT a = true) (huV : u ≤ V) (hlev : V < lev (sub a V))
    (h : g ≤ psi (shf V V' (lev (sub a V))) z z ∨ ∃ d ∈ comps u (shf V V' (lev (sub a V))), g ≤ d) :
    g ≤ psi (shf V V' a) z z ∨ ∃ d ∈ comps u (shf V V' a), g ≤ d := by
  cases hA : sub a V with
  | z => rw [hA] at hlev; exact absurd hlev (T.not_lt_z V)
  | psi s0 y0 c0 =>
    rw [hA] at hlev h
    simp only [lev_psi] at hlev h
    have hAot : isOT (psi s0 y0 c0) = true := by rw [← hA]; exact isOT_sub_sfx ha V
    have hs0 : isOT s0 = true := isOT_sub hAot
    have hs0a : s0 < a := lev_sub_lt ha hA
    have hVV' : V ≤ V' := le_of_lt hVV
    have hff : shf V V' s0 < shf V V' a := shf_lt_shf hV hV' hVV' hs0 ha (le_of_lt hlev) hs0a
    have hfu : ¬ shf V V' s0 < u := not_lt.mpr
      (le_trans huV (le_trans hVV' (le_shf hV hV' hVV' hs0 (le_of_lt hlev))))
    have hfa : shf V V' a = add V' (psi (shf V V' s0) (sh V V' y0) (sh V V' c0)) := by
      show add V' (sh V V' (sub a V)) = add V' (psi (shf V V' s0) (sh V V' y0) (sh V V' c0))
      rw [hA, sh_psi_gt hlev]
    obtain ⟨P, hP, _⟩ := add_eq_app_prefix V' (psi (shf V V' s0) (sh V V' y0) (sh V V' c0))
    rcases h with h1 | ⟨d, hd, h3⟩
    · exact Or.inl (le_trans h1 (psi_le_psi_of (Or.inl hff)))
    · refine Or.inr ⟨d, ?_, h3⟩
      rw [hfa, hP, comps_app]
      exact List.mem_append_right _ (comps_psi_mem_of hfu (Or.inr (Or.inr (Or.inl hd))))

/-- **A component of `W` in `W + (ψ_s(y) + c)`**: it is kept, or it belongs to an absorbed summand. -/
theorem comps_add_split (u s y c : T) : ∀ W : T, isOT W = true → ∀ g ∈ comps u W,
    g ∈ comps u (add W (psi s y c)) ∨ ∃ q ∈ summands W, q < psi s y z ∧ g ∈ comps u q
  | z, _, g, hg => by simp [comps] at hg
  | psi a b c0, hW, g, hg => by
    rw [add_psi_psi]
    by_cases hlt : psi a b z < psi s y z
    · right
      obtain ⟨q, hq, hgq⟩ := comps_to_summand hg
      have hqh : q ≤ psi a b z := summands_le_head hW q hq
      exact ⟨q, hq, lt_of_le_of_lt hqh hlt, hgq⟩
    · rw [if_neg hlt]
      simp only [comps, List.mem_append] at hg
      rcases hg with hg | hg
      · left; simp only [comps, List.mem_append]; exact Or.inl hg
      · rcases comps_add_split u s y c c0 (isOT_rest hW) g hg with h | ⟨q, hq, hql, hgq⟩
        · left; exact mem_comps_tail h
        · right
          exact ⟨q, by simp only [summands, List.mem_cons]; exact Or.inr hq, hql, hgq⟩

/-- **The absorbed summands at a base `a`** that the term lemmas do not cover: `q` is a summand of `V′` below the
head `h = ψ_s(y)` of `a − V`, `u < s`, and not (`s = V` and `q` is a summand of `V`). -/
def AbsBase (V V' u a q : T) : Prop :=
  q ∈ summands V' ∧ q < head (sub a V) ∧ u < lev (sub a V) ∧ ¬ (lev (sub a V) = V ∧ q ∈ summands V)

/-- **The base of the descent**: a component of `V′` is below a component of `f(a)`, or it belongs to an absorbed
summand that the term lemmas do not cover. -/
theorem vdu_base {V V' u a : T} (hV' : isOT V' = true) (ha : isOT a = true) (huV : u ≤ V)
    (hlev : ¬ V < lev (sub a V)) :
    ∀ g ∈ comps u V', (∃ d ∈ comps u (shf V V' a), g ≤ d) ∨ ∃ q, AbsBase V V' u a q ∧ g ∈ comps u q := by
  have hfix : sh V V' (sub a V) = sub a V := sh_fix (isOT_sub_sfx ha V) hlev
  have hfa : shf V V' a = add V' (sub a V) := by
    show add V' (sh V V' (sub a V)) = add V' (sub a V)
    rw [hfix]
  intro g hg
  unfold AbsBase
  cases hA : sub a V with
  | z =>
    rw [hfa, hA, add_z_right]
    exact Or.inl ⟨g, hg, le_refl _⟩
  | psi s y c =>
    rw [hA] at hfa
    obtain ⟨P, hP, _⟩ := add_eq_app_prefix V' (psi s y c)
    have htail : ∀ {d : T}, d ∈ comps u (psi s y c) → d ∈ comps u (shf V V' a) := by
      intro d hd
      rw [hfa, hP, comps_app]
      exact List.mem_append_right _ hd
    rcases comps_add_split u s y c V' hV' g hg with hk | ⟨q, hq, hql, hgq⟩
    · exact Or.inl ⟨g, by rw [hfa]; exact hk, le_refl _⟩
    · by_cases hu : u < s
      · by_cases hv : s = V ∧ q ∈ summands V
        · have hsu : ¬ s < u := not_lt.mpr (le_of_lt hu)
          have hgV : g ∈ comps u s := by rw [hv.1]; exact comps_of_mem_summands hv.2 hgq
          exact Or.inl ⟨g, htail (comps_psi_mem_of hsu (Or.inr (Or.inr (Or.inl hgV)))), le_refl _⟩
        · exact Or.inr ⟨q, ⟨hq, hql, hu, hv⟩, hgq⟩
      · left
        obtain ⟨sq, yq, rfl⟩ := G.mem_summands_form hq
        have hqot : isOT (psi sq yq z) = true := isOT_of_mem_summands hV' hq
        have hql' : psi sq yq z < psi s y z := hql
        rcases psi_lt_psi_z_iff.mp hql' with hs | ⟨hss, hy⟩
        · have hsqu : sq < u := lt_of_lt_of_le hs (not_lt.mp hu)
          simp only [comps, List.mem_append] at hgq
          rcases hgq with hgq | hgq
          · rw [if_pos (show lt sq u = true from hsqu)] at hgq; simp at hgq
          · simp at hgq
        · subst hss
          by_cases hsu : sq < u
          · simp only [comps, List.mem_append] at hgq
            rcases hgq with hgq | hgq
            · rw [if_pos (show lt sq u = true from hsu)] at hgq; simp at hgq
            · simp at hgq
          · have hus : u = sq := le_antisymm (not_lt.mp hsu) (not_lt.mp hu)
            have hyc : y ∈ comps u (psi sq y c) := comps_psi_mem_of hsu (Or.inl rfl)
            simp only [comps, List.mem_append] at hgq
            rcases hgq with hgq | hgq
            · rw [if_neg (show ¬ lt sq u = true from hsu)] at hgq
              simp only [List.mem_cons, List.mem_append] at hgq
              rcases hgq with rfl | hgq | hgq
              · exact ⟨y, htail hyc, le_of_lt hy⟩
              · have hgy : g < yq := comps_lt hqot g (by rw [← hus]; exact hgq)
                exact ⟨y, htail hyc, le_of_lt (lt_trans hgy hy)⟩
              · exact ⟨g, htail (comps_psi_mem_of hsu (Or.inr (Or.inr (Or.inl hgq)))), le_refl _⟩
            · simp at hgq

/-- With fuel `size a` the descent reaches a base. -/
theorem desc_base (V : T) : ∀ (n : Nat) (a : T), size a ≤ n → ¬ V < lev (sub (desc V n a) V)
  | 0, a, hn => by
    cases a with
    | z => simp [desc, sub]
    | psi a' b' c' => simp [size] at hn
  | n + 1, a, hn => by
    by_cases h : lt V (lev (sub a V)) = true
    · simp only [desc, if_pos h]
      have hne : sub a V ≠ z := by
        intro h0; rw [h0] at h; exact T.not_lt_z V h
      have h1 := size_lev_lt hne
      have h2 := size_sub_le a V
      exact desc_base V n _ (by omega)
    · simp only [desc, if_neg h]
      exact h

/-- **The descent**: a component of `V′` is `≤ Ω_{f(a)}`, below a component of `f(a)`, or it belongs to a summand
absorbed at the base `desc V n a` that the term lemmas do not cover. -/
theorem vdu_desc {V V' u : T} (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V') (huV : u ≤ V) :
    ∀ (n : Nat) (a : T), size a ≤ n → isOT a = true → ∀ g ∈ comps u V',
      (g ≤ psi (shf V V' a) z z ∨ ∃ d ∈ comps u (shf V V' a), g ≤ d) ∨
        ∃ q, AbsBase V V' u (desc V n a) q ∧ g ∈ comps u q
  | 0, a, hn, ha, g, hg => by
    have hb := desc_base V 0 a hn
    simp only [desc] at hb ⊢
    rcases vdu_base hV' ha huV hb g hg with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  | n + 1, a, hn, ha, g, hg => by
    by_cases h : lt V (lev (sub a V)) = true
    · simp only [desc, if_pos h]
      have hne : sub a V ≠ z := by
        intro h0; rw [h0] at h; exact T.not_lt_z V h
      have h1 := size_lev_lt hne
      have h2 := size_sub_le a V
      have hot : isOT (lev (sub a V)) = true := by
        have hAot := isOT_sub_sfx ha V
        cases hA : sub a V with
        | z => exact absurd hA hne
        | psi s y c => rw [hA] at hAot; exact isOT_sub hAot
      rcases vdu_desc hV hV' hVV huV n _ (by omega) hot g hg with hs | hs
      · exact Or.inl (vdu_step hV hV' hVV ha huV h hs)
      · exact Or.inr hs
    · simp only [desc, if_neg h]
      rcases vdu_base hV' ha huV h g hg with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'

/-- **The residual of `VDomU`**: `VDomU` asked only for the components of the summands `q` of `V′` that are absorbed
at the base `a* = desc V (size a) a` (`q < h`, `h = ψ_s(y)` the head of `a* − V`), with `u < s` and not
(`s = V` and `q` is a summand of `V`). -/
def VDomUR (V V' a : T) (Lv : List T) (u : T) : Prop :=
  ∀ q, AbsBase V V' u (desc V (size a) a) q → ∀ g ∈ comps u q,
    g ≤ psi (shf V V' a) z z ∨ g ≤ sh V V' (spArg a z (sumN Lv)) ∨ ∃ d ∈ comps u (shf V V' a), g ≤ d

theorem vDomU_of_R {V V' a : T} {Lv : List T} {u : T} (hV : isOT V = true) (hV' : isOT V' = true)
    (hVV : V < V') (ha : isOT a = true) (huV : u ≤ V) (h : VDomUR V V' a Lv u) : VDomU V V' a Lv u := by
  intro g hg
  rcases vdu_desc hV hV' hVV huV (size a) a (Nat.le_refl _) ha g hg with (h1 | h3) | ⟨q, hq, hgq⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inr h3)
  · exact h q hq g hgq

/-- The residual is a restriction of `VDomU`. -/
theorem vDomUR_of_vDomU {V V' a : T} {Lv : List T} {u : T} (h : VDomU V V' a Lv u) : VDomUR V V' a Lv u :=
  fun q hq g hgq => h g (comps_of_mem_summands hq.1 hgq)

/-- **The hypothesis `hVD` of `translation_order_res30`** from the residual `VDomUR` at the copy frames. -/
theorem t2VRAK_VDomU_of_R
    (hR : V3Main.T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomUR V V' a Lv u) M)) :
    V3Main.T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M) := by
  intro M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV
  obtain ⟨_, _, hV'ot, hVV⟩ :=
    V3Main.t2CopyResV3 C.std C.ne (V3Main.coreW C.S C.I) hz h2 r L hlen hr n hn σ ρP hCN hCP hGP
  have hrP : r < (G2 M r L (n - 1)).length := Nat.lt_of_le_of_lt hri hi
  exact vDomU_of_R (hGP.ot_v r hrP) hV'ot hVV (hGP.ot_v i hi) huV
    (hR M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV)

#print axioms vDomU_of_R
#print axioms vDomUR_of_vDomU
#print axioms t2VRAK_VDomU_of_R

end Ytosk.ACpV
