/-
**fd-inputs: `FDIn` only at the levels below `V` and only for the absorbed summands (2026-11-15, agent CpF).**

The descent of V3ACpVVDom (agent CpV: `desc`, `vdu_step`, `vdu_base`, `vdu_desc`, for the levels `u ≤ V`) is repeated
here for every level `u ≤ V′` (`vdf_step`, `vdf_base`, `vdf_desc`; the proofs are those of V3ACpVVDom with the level
hypothesis `u ≤ V′`, and `vdf_base` needs none; `AbsBase` here excludes every summand of the subscript `s` of the
head of `a* − V`, not only the case `s = V`).  At a level `u ≥ V` nothing is left: an absorbed summand that the
base does not cover needs `u < s ≤ V` (`AbsBase`), and above `V′` the term `V′` has no component (`vDomF_ge`).
So `VDomF V V′ a` is a statement about the levels `u < V` and the summands with `AbsBase` only, and the second field of
`FDIn` is empty at `u = V` (`comps V V = []`).  `FDInLow` is the remaining statement (`fdIn_of_low`,
`t2CopyK_FDIn_of_low`, `hIn_of_low`).  `FDInLow2` asks its second field only for the components of `V` that are not
components of `V′` (`fdInLow_of_low2`, `hIn_of_low2`).
-/
import Ytosk.V3ACpFFDIn

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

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
theorem vdf_step {V V' u a g : T} (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V')
    (ha : isOT a = true) (huV : u ≤ V') (hlev : V < lev (sub a V))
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
      (le_trans huV (le_shf hV hV' hVV' hs0 (le_of_lt hlev)))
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
head `h = ψ_s(y)` of `a − V`, `u < s`, and `q` is not a summand of `s` (the components of a summand of `s` are components
of the subscript `s` of `h`; V3ACpVVDom excludes only the case `s = V`, `q` a summand of `V`). -/
def AbsBase (V V' u a q : T) : Prop :=
  q ∈ summands V' ∧ q < head (sub a V) ∧ u < lev (sub a V) ∧ q ∉ summands (lev (sub a V))

/-- **The base of the descent**: a component of `V′` is below a component of `f(a)`, or it belongs to an absorbed
summand that the term lemmas do not cover. -/
theorem vdf_base {V V' u a : T} (hV' : isOT V' = true) (ha : isOT a = true)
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
      · by_cases hv : q ∈ summands s
        · have hsu : ¬ s < u := not_lt.mpr (le_of_lt hu)
          have hgV : g ∈ comps u s := comps_of_mem_summands hv hgq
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
theorem vdf_desc {V V' u : T} (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V') (huV : u ≤ V') :
    ∀ (n : Nat) (a : T), size a ≤ n → isOT a = true → ∀ g ∈ comps u V',
      (g ≤ psi (shf V V' a) z z ∨ ∃ d ∈ comps u (shf V V' a), g ≤ d) ∨
        ∃ q, AbsBase V V' u (desc V n a) q ∧ g ∈ comps u q
  | 0, a, hn, ha, g, hg => by
    have hb := desc_base V 0 a hn
    simp only [desc] at hb ⊢
    rcases vdf_base hV' ha hb g hg with h | h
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
      rcases vdf_desc hV hV' hVV huV n _ (by omega) hot g hg with hs | hs
      · exact Or.inl (vdf_step hV hV' hVV ha huV h hs)
      · exact Or.inr hs
    · simp only [desc, if_neg h]
      rcases vdf_base hV' ha h g hg with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'

/-- **`VDomF` at the levels `u ≥ V`**, for terms: every component of `V′` at `u` is at most `Ω_{f(a)}` or below a
component of `f(a)`. -/
theorem vDomF_ge {V V' a u : T} (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V')
    (ha : isOT a = true) (hVu : V ≤ u) :
    ∀ g ∈ comps u V', g ≤ psi (shf V V' a) z z ∨ ∃ d ∈ comps u (shf V V' a), g ≤ d := by
  intro g hg
  by_cases hu : u ≤ V'
  · rcases vdf_desc hV hV' hVV hu (size a) a (Nat.le_refl _) ha g hg with h | ⟨q, hq, _⟩
    · exact h
    · exfalso
      exact desc_base V (size a) a (Nat.le_refl _) (lt_of_le_of_lt hVu hq.2.2.1)
  · have h0 : comps u V' = [] := comps_nil_of_le hV' (le_of_lt (lt_of_not_ge hu))
    rw [h0] at hg
    simp at hg

/-- **`FDIn` at the levels below `V`**: the components of the summands of `V′` with `AbsBase` (absorbed at the base
`a* = desc V (size a) a` of the descent, `u < s`, not a summand of `s`), and the components of `V`. -/
def FDInLow (V V' a : T) (Lv : List T) (cv : T) : Prop :=
  ∀ s y, cv = psi s y z → V < s →
    lt (spArg a z (sumN Lv)) y = true → lt (psi a z z) (psi s y z) = true →
    ∀ u, u < V →
      (∀ q, AbsBase V V' u (desc V (size a) a) q → ∀ g ∈ comps u q,
        g ≤ psi (shf V V' a) z z ∨ ∃ d ∈ comps u (shf V V' a), g ≤ d) ∧
      (∀ d ∈ comps u V, d ≤ psi (shf V V' a) z z ∨ ∃ e ∈ comps u (shf V V' a), d ≤ e)

/-- `FDIn` gives `FDInLow` (so `FDInLow` is not stronger). -/
theorem fdInLow_of_in {V V' a : T} {Lv : List T} {cv : T} (hV : isOT V = true) (hV' : isOT V' = true)
    (hVV : V < V') (ha : isOT a = true) (hVa : V ≤ a) (h : FDIn V V' a Lv cv) : FDInLow V V' a Lv cv := by
  intro s y hcv hVs h1 h2 u huV
  obtain ⟨hD, hR⟩ := h s y hcv hVs h1 h2
  have hua : ¬ lt (shf V V' a) u = true := not_lt.mpr
    (le_trans (le_of_lt huV) (le_trans hVa (le_shf_self hV hV' (le_of_lt hVV) ha hVa)))
  exact ⟨fun q hq g hgq => hD u hua g (comps_of_mem_summands hq.1 hgq), hR u (le_of_lt huV)⟩

/-- **`FDIn` from `FDInLow`**, for standard `V < V′` and standard `a`. -/
theorem fdIn_of_low {V V' a : T} {Lv : List T} {cv : T} (hV : isOT V = true) (hV' : isOT V' = true)
    (hVV : V < V') (ha : isOT a = true) (h : FDInLow V V' a Lv cv) : FDIn V V' a Lv cv := by
  intro s y hcv hVs h1 h2
  have hL := h s y hcv hVs h1 h2
  refine ⟨?_, ?_⟩
  · intro u _ g hg
    by_cases hVu : V ≤ u
    · exact vDomF_ge hV hV' hVV ha hVu g hg
    · have huV : u < V := lt_of_not_ge hVu
      rcases vdf_desc hV hV' hVV (le_of_lt (lt_trans huV hVV)) (size a) a (Nat.le_refl _) ha g hg with
        h' | ⟨q, hq, hgq⟩
      · exact h'
      · exact (hL u huV).1 q hq g hgq
  · intro u huV d hd
    rcases (le_iff _ _).mp huV with hlt | heq
    · exact (hL u hlt).2 d hd
    · rw [heq, comps_nil_of_le hV (le_refl _)] at hd
      simp at hd

/-- **`T2CopyK FDIn`** at a step of type `t = 2` from `T2CopyK FDInLow`. -/
theorem t2CopyK_FDIn_of_low {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (h2 : TRIO.srow M (M.length - 1) = 2) (h : T2CopyK FDInLow M) : T2CopyK FDIn M := by
  have I := coreW C.S C.I
  have hCR := t2CopyResV3 C.std C.ne I hz h2
  intro r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL
  change Cons (G2 M r L n) σ at hCN
  change Cons (G2 M r L (n - 1)) ρP at hCP
  change Good3 (G2 M r L (n - 1)) ρP at hGP
  change i < (G2 M r L (n - 1)).length at hi
  obtain ⟨_, _, hV', hVV⟩ := hCR r L hlen hr n hn σ ρP hCN hCP hGP
  have hrP : r < (G2 M r L (n - 1)).length := Nat.lt_of_le_of_lt hri hi
  exact fdIn_of_low (hGP.ot_v r hrP) hV' hVV (hGP.ot_v i hi)
    (h r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL)

/-- The residual `T2CopyK FDIn` of `hFD_res`, `hN_res4` from `T2CopyK FDInLow`. -/
theorem hIn_of_low (h : T2AtV3 (fun M _ => T2CopyK FDInLow M)) : T2AtV3 (fun M _ => T2CopyK FDIn M) :=
  fun M ρ rk C hz h2 => t2CopyK_FDIn_of_low C hz h2 (h M ρ rk C hz h2)

/-- **`FDInLow` with the second field asked only for the components of `V` that are not components of `V′`**
(a component of `V` that is a component of `V′` is covered by the first field and the descent). -/
def FDInLow2 (V V' a : T) (Lv : List T) (cv : T) : Prop :=
  ∀ s y, cv = psi s y z → V < s →
    lt (spArg a z (sumN Lv)) y = true → lt (psi a z z) (psi s y z) = true →
    ∀ u, u < V →
      (∀ q, AbsBase V V' u (desc V (size a) a) q → ∀ g ∈ comps u q,
        g ≤ psi (shf V V' a) z z ∨ ∃ d ∈ comps u (shf V V' a), g ≤ d) ∧
      (∀ d ∈ comps u V, d ∈ comps u V' ∨
        (d ≤ psi (shf V V' a) z z ∨ ∃ e ∈ comps u (shf V V' a), d ≤ e))

theorem fdInLow2_of_low {V V' a : T} {Lv : List T} {cv : T} (h : FDInLow V V' a Lv cv) :
    FDInLow2 V V' a Lv cv :=
  fun s y hcv hVs h1 h2 u huV =>
    ⟨(h s y hcv hVs h1 h2 u huV).1, fun d hd => Or.inr ((h s y hcv hVs h1 h2 u huV).2 d hd)⟩

theorem fdInLow_of_low2 {V V' a : T} {Lv : List T} {cv : T} (hV : isOT V = true) (hV' : isOT V' = true)
    (hVV : V < V') (ha : isOT a = true) (h : FDInLow2 V V' a Lv cv) : FDInLow V V' a Lv cv := by
  intro s y hcv hVs h1 h2 u huV
  obtain ⟨hA, hB⟩ := h s y hcv hVs h1 h2 u huV
  refine ⟨hA, fun d hd => ?_⟩
  rcases hB d hd with hd' | hb
  · rcases vdf_desc hV hV' hVV (le_of_lt (lt_trans huV hVV)) (size a) a (Nat.le_refl _) ha d hd' with
      h' | ⟨q, hq, hgq⟩
    · exact h'
    · exact hA q hq d hgq
  · exact hb

/-- **`T2CopyK FDIn`** at a step of type `t = 2` from `T2CopyK FDInLow2`. -/
theorem t2CopyK_FDIn_of_low2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (h2 : TRIO.srow M (M.length - 1) = 2) (h : T2CopyK FDInLow2 M) : T2CopyK FDIn M := by
  have I := coreW C.S C.I
  have hCR := t2CopyResV3 C.std C.ne I hz h2
  intro r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL
  change Cons (G2 M r L n) σ at hCN
  change Cons (G2 M r L (n - 1)) ρP at hCP
  change Good3 (G2 M r L (n - 1)) ρP at hGP
  change i < (G2 M r L (n - 1)).length at hi
  obtain ⟨_, _, hV', hVV⟩ := hCR r L hlen hr n hn σ ρP hCN hCP hGP
  have hrP : r < (G2 M r L (n - 1)).length := Nat.lt_of_le_of_lt hri hi
  exact fdIn_of_low (hGP.ot_v r hrP) hV' hVV (hGP.ot_v i hi)
    (fdInLow_of_low2 (hGP.ot_v r hrP) hV' hVV (hGP.ot_v i hi)
      (h r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL))

/-- The residual `T2CopyK FDIn` of `hFD_res`, `hN_res4` from `T2CopyK FDInLow2`. -/
theorem hIn_of_low2 (h : T2AtV3 (fun M _ => T2CopyK FDInLow2 M)) : T2AtV3 (fun M _ => T2CopyK FDIn M) :=
  fun M ρ rk C hz h2 => t2CopyK_FDIn_of_low2 C hz h2 (h M ρ rk C hz h2)

#print axioms vdf_desc
#print axioms vDomF_ge
#print axioms fdIn_of_low
#print axioms fdInLow_of_in
#print axioms hIn_of_low
#print axioms hIn_of_low2

end Ytosk.ACpF
