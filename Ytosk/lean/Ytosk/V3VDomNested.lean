import Ytosk.V3TopVDom

namespace Ytosk
open T Classical

/-- The subscripts above `V` actually visited by `sh`, with the same fuel as `compsAN`. -/
def nestedSubs (V : T) : Nat → T → List T
  | 0, _ => []
  | _ + 1, z => []
  | n + 1, psi s y c =>
    (if V < s then s :: (nestedSubs V n y ++ nestedSubs V n (sub s V)) else []) ++ nestedSubs V n c

/-- The injected components retain the identity of the nested subscript that introduced them. -/
theorem comps_sh_levA_keep (V V' : T) {u : T} (huV : u ≤ V) :
    ∀ (n : Nat) (t g' : T), size t ≤ n → g' ∈ comps u (sh V V' t) →
      (∃ g ∈ compsAN V u n t, g' = sh V V' g) ∨ (∃ g ∈ comps u t, g' = g) ∨
        ∃ s ∈ nestedSubs V n t, g' ∈ comps u (VDomP.keep V' (sh V V' (sub s V)))
  | 0, t, g', hn, hg => by
    cases t with
    | z => simp [comps] at hg
    | psi => simp [size] at hn
  | n + 1, t, g', hn, hg => by
    cases t with
    | z => simp [comps] at hg
    | psi s y c =>
      have hny : size y ≤ n := by simp [size] at hn; omega
      have hnc : size c ≤ n := by simp [size] at hn; omega
      have hns : size (sub s V) ≤ n := by have := size_sub_le s V; simp [size] at hn; omega
      have hA : ∀ {g}, g ∈ compsAN V u n c → g ∈ compsAN V u (n + 1) (psi s y c) := fun h => by
        simp only [compsAN, List.mem_append]; exact Or.inr h
      have hC : ∀ {v}, v ∈ nestedSubs V n c → v ∈ nestedSubs V (n + 1) (psi s y c) := by
        intro v hv
        simp only [nestedSubs, List.mem_append]
        exact Or.inr hv
      have htail : g' ∈ comps u (sh V V' c) →
          (∃ g ∈ compsAN V u (n + 1) (psi s y c), g' = sh V V' g) ∨
          (∃ g ∈ comps u (psi s y c), g' = g) ∨
          ∃ v ∈ nestedSubs V (n + 1) (psi s y c), g' ∈ comps u (VDomP.keep V' (sh V V' (sub v V))) := by
        intro h
        rcases comps_sh_levA_keep V V' huV n c g' hnc h with ⟨g, hg, e⟩ | ⟨g, hg, e⟩ | ⟨v, hv, hg⟩
        · exact Or.inl ⟨g, hA hg, e⟩
        · exact Or.inr (Or.inl ⟨g, mem_comps_tail hg, e⟩)
        · exact Or.inr (Or.inr ⟨v, hC hv, hg⟩)
      by_cases hVs : V < s
      · have hsu : ¬ s < u := fun h => absurd (lt_of_lt_of_le h huV) (not_lt.mpr (le_of_lt hVs))
        have hmov : ∀ {g}, g = y ∨ g ∈ compsAN V u n y ∨ g ∈ compsAN V u n (sub s V) →
            g ∈ compsAN V u (n + 1) (psi s y c) := by
          intro g h
          simp only [compsAN, List.mem_append]
          left
          rw [if_pos ⟨hsu, hVs⟩]
          simp only [List.mem_cons, List.mem_append]
          exact h
        have hSubs : ∀ {v}, v = s ∨ v ∈ nestedSubs V n y ∨ v ∈ nestedSubs V n (sub s V) →
            v ∈ nestedSubs V (n + 1) (psi s y c) := by
          intro v hv
          simp only [nestedSubs, if_pos hVs, List.mem_append, List.mem_cons]
          exact Or.inl hv
        rw [sh_psi_gt hVs] at hg
        simp only [comps, List.mem_append] at hg
        rcases hg with hg | hg
        · by_cases hf : shf V V' s < u
          · rw [if_pos (show lt (shf V V' s) u = true from hf)] at hg; simp at hg
          rw [if_neg (show ¬ lt (shf V V' s) u = true from hf)] at hg
          simp only [List.mem_cons, List.mem_append] at hg
          rcases hg with rfl | hg | hg
          · exact Or.inl ⟨y, hmov (Or.inl rfl), rfl⟩
          · rcases comps_sh_levA_keep V V' huV n y g' hny hg with ⟨g, hg, e⟩ | ⟨g, hg, e⟩ | ⟨v, hv, hg⟩
            · exact Or.inl ⟨g, hmov (Or.inr (Or.inl hg)), e⟩
            · exact Or.inr (Or.inl ⟨g, comps_psi_mem_of hsu (Or.inr (Or.inl hg)), e⟩)
            · exact Or.inr (Or.inr ⟨v, hSubs (Or.inr (Or.inl hv)), hg⟩)
          · unfold shf at hg
            rw [VDomP.add_eq_app_keep, comps_app] at hg
            rcases List.mem_append.mp hg with hg | hg
            · exact Or.inr (Or.inr ⟨s, hSubs (Or.inl rfl), hg⟩)
            · rcases comps_sh_levA_keep V V' huV n (sub s V) g' hns hg with ⟨g, hg, e⟩ | ⟨g, hg, e⟩ | ⟨v, hv, hg⟩
              · exact Or.inl ⟨g, hmov (Or.inr (Or.inr hg)), e⟩
              · exact Or.inr (Or.inl ⟨g, comps_psi_mem_of hsu
                  (Or.inr (Or.inr (Or.inl (comps_sub_sub u s V hg)))), e⟩)
              · exact Or.inr (Or.inr ⟨v, hSubs (Or.inr (Or.inr hv)), hg⟩)
        · exact htail hg
      · rw [sh_psi_le hVs] at hg
        simp only [comps, List.mem_append] at hg
        rcases hg with hg | hg
        · by_cases hf : s < u
          · rw [if_pos (show lt s u = true from hf)] at hg; simp at hg
          · rw [if_neg (show ¬ lt s u = true from hf)] at hg
            simp only [List.mem_cons, List.mem_append] at hg
            rcases hg with e | hg | hg
            · exact Or.inr (Or.inl ⟨y, comps_psi_mem_of hf (Or.inl rfl), e⟩)
            · exact Or.inr (Or.inl ⟨g', comps_psi_mem_of hf (Or.inr (Or.inl hg)), rfl⟩)
            · exact Or.inr (Or.inl ⟨g', comps_psi_mem_of hf (Or.inr (Or.inr (Or.inl hg))), rfl⟩)
        · exact htail hg

end Ytosk

#print axioms Ytosk.comps_sh_levA_keep

namespace Ytosk
open T Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- Every prefix injected at a nested subscript fits inside the prefix retained in `f(a)`. -/
def NestedKeep (V V' a s : T) : Prop :=
  ∀ n t, t ∈ nestedSubs V n (sub s V) →
    VDomP.Prefix (VDomP.keep V' (sh V V' (sub t V))) (VDomP.keep V' (sh V V' (sub a V)))

/-- Every visited subscript is a standard subterm of a standard input. -/
theorem nestedSubs_ot (V : T) : ∀ n {x t : T}, isOT x = true → t ∈ nestedSubs V n x → isOT t = true
  | 0, _, _, _, h => by simp [nestedSubs] at h
  | n + 1, z, _, _, h => by simp [nestedSubs] at h
  | n + 1, psi s y c, t, hx, h => by
    simp only [nestedSubs, List.mem_append] at h
    rcases h with h | h
    · by_cases hVs : V < s
      · rw [if_pos hVs] at h
        simp only [List.mem_cons, List.mem_append] at h
        rcases h with rfl | h | h
        · exact isOT_sub hx
        · exact nestedSubs_ot V n (isOT_arg hx) h
        · exact nestedSubs_ot V n (isOT_sub_sfx (isOT_sub hx) V) h
      · rw [if_neg hVs] at h; simp at h
    · exact nestedSubs_ot V n (isOT_rest hx) h

/-- A moving head of the right summand absorbs every summand of `V'`. -/
theorem keep_sh_eq_z_of_moving_head {V V' x : T}
    (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V')
    (hx : isOT x = true) (hh : V < lev x) : VDomP.keep V' (sh V V' x) = z := by
  cases x with
  | z => exact False.elim (T.not_lt_z V hh)
  | psi t b c =>
    have hVt : V < t := hh
    rw [sh_psi_gt hVt]
    have ht : V' ≤ shf V V' t := le_shf hV hV' (le_of_lt hVV) (isOT_sub hx) (le_of_lt hVt)
    cases V' with
    | z => rfl
    | psi d e f =>
      have hd : d < shf V (psi d e f) t := lt_of_lt_of_le (sub_lt d e f) ht
      rw [VDomP.keep, if_pos (T.psi_lt_psi.mpr (Or.inl hd))]

/-- Only nested subscripts whose subtraction has a nonmoving head need a prefix premise. -/
def NestedKeepLow (V V' a s : T) : Prop :=
  ∀ n t, t ∈ nestedSubs V n (sub s V) → ¬ V < lev (sub t V) →
    VDomP.Prefix (VDomP.keep V' (sh V V' (sub t V))) (VDomP.keep V' (sh V V' (sub a V)))

theorem nestedKeep_of_low {V V' a s : T}
    (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V')
    (hs : isOT s = true) (h : NestedKeepLow V V' a s) : NestedKeep V V' a s := by
  intro n t ht
  by_cases hm : V < lev (sub t V)
  · have hot : isOT t = true := nestedSubs_ot V n (isOT_sub_sfx hs V) ht
    rw [keep_sh_eq_z_of_moving_head hV hV' hVV (isOT_sub_sfx hot V) hm]
    exact ⟨VDomP.keep V' (sh V V' (sub a V)), rfl⟩
  · exact h n t ht hm

/-- The structural nested-prefix condition, only at the rewritten frames above `V`. -/
def VDomNested (V V' a : T) (Lv : List T) (cv _u : T) : Prop :=
  V < a → ∀ s y, cv = psi s y z → V < s →
    lt (sh V V' (spArg a z (sumN Lv))) (sh V V' y) = true →
    lt (psi (shf V V' a) z z) (psi (shf V V' s) (sh V V' y) z) = true →
    (split (sh V V' y) (psi (succ (shf V V' s)) z z)).1 ≠ z → NestedKeepLow V V' a s

def KVNested (V V' a : T) (Lv : List T) (cv u : T) : Prop :=
  VDomNested V V' a Lv cv u ∧ KAG2 V V' a Lv cv u

/-- Component origins separate the already bounded source components from nested injections. -/
theorem qVRAshK_KVNested : QVRAshK KVNested := by
  intro V V' a Lv cv u hV hV' hVV ha hVa hs hp hlev huV hK hQ
  obtain ⟨hVD, hKA, hKG⟩ := hK
  have hVV' : V ≤ V' := le_of_lt hVV
  have hLs : ∀ t ∈ Lv, Single t := fun t ht => hs t (List.mem_append_left _ ht)
  have hLp : Lv.Pairwise (fun a b => b ≤ a) := (List.pairwise_append.mp hp).1
  obtain ⟨hSot, hSsum⟩ := sumN_dec Lv hLs hLp
  have hlev' : V < a ∨ ∀ q ∈ summands (sumN Lv), lev q ≠ V := by
    rcases hlev with h | h
    · exact Or.inl h
    · right; rw [hSsum]; intro q hq; exact ne_of_gt (h q (List.mem_append_left _ hq))
  have hBot : isOT (spArg a z (sumN Lv)) = true := isOT_spArg a (sumN Lv) z rfl hSot
  have hB : spArg (shf V V' a) z (sumN (Lv.map (sh V V'))) = sh V V' (spArg a z (sumN Lv)) := by
    rw [← sh_sumN hV hV' hVV (fun t ht => (hLs t ht).1)]
    have hsp := sh_spArg hV hV' hVV ha hVa (b := z) rfl hSot hlev'
    rw [sh_z] at hsp
    exact hsp
  obtain ⟨hcvot, s, y, hcv⟩ := hs cv (by simp)
  subst hcv
  have hsot : isOT s = true := isOT_sub hcvot
  have huf : u ≠ shf V V' a := ne_of_lt
    (lt_of_le_of_lt huV (lt_of_lt_of_le hVV (le_shf hV hV' hVV' ha hVa)))
  have hyot : isOT y = true := isOT_arg hcvot
  have hfa : isOT (shf V V' a) = true := isOT_shf hV hV' hVV ha
  have hua : ¬ a < u := not_lt.mpr (le_trans huV hVa)
  intro s' y' hcv' ht' hhi' _ g' hg'
  rw [hB] at ht' ⊢
  by_cases hVs : V < s
  · rw [sh_psi_gt hVs, sh_z] at hcv'
    simp only [psi.injEq] at hcv'
    obtain ⟨rfl, rfl, -⟩ := hcv'
    have hsy : isOT (psi s y z) = true := hcvot
    have ht1 : lt (spArg a z (sumN Lv)) y = true :=
      (sh_lt_iff hV hV' hVV' hBot hyot).mp ht'.1
    have ht2 : lt (psi a z z) (psi s y z) = true := by
      by_cases hVa' : V < a
      · have e1 : sh V V' (psi a z z) = psi (shf V V' a) z z := by rw [sh_psi_gt hVa', sh_z]
        have e2 : sh V V' (psi s y z) = psi (shf V V' s) (sh V V' y) z := by rw [sh_psi_gt hVs, sh_z]
        have h2 : sh V V' (psi a z z) < sh V V' (psi s y z) := by rw [e1, e2]; exact ht'.2
        exact (sh_lt_iff hV hV' hVV' (isOT_psi_zz ha) hsy).mp h2
      · have hVa2 : a = V := by
          rcases (le_iff _ _).mp hVa with h | h
          · exact absurd h hVa'
          · exact h.symm
        show psi a z z < psi s y z
        rw [T.psi_lt_psi]; left; rw [hVa2]; exact hVs
    have hsplit := sh_split hV hV' hVV (sh_lt_om_succ hV hV' hVV hsot hVs) hyot
    have hhi : (split y (psi (succ s) z z)).1 ≠ z := by
      intro h; apply hhi'; rw [hsplit, h, sh_z]
    have hQ' := hQ s y rfl ⟨ht1, ht2⟩ hhi hua
    have has : a ≤ s := by
      have h2 : psi a z z < psi s y z := ht2
      rw [T.psi_lt_psi] at h2
      rcases h2 with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact le_of_lt h
      · rw [h]
      · rw [h]
    have hVs' : V ≤ s := le_of_lt hVs
    have hOmA : psi (shf V V' a) z z ≤ psi (shf V V' s) z z := by
      rcases (le_iff _ _).mp has with h | h
      · exact psi_le_psi_of (Or.inl (shf_lt_shf hV hV' hVV' ha hsot hVa h))
      · rw [h]
    have hOmS : psi s z z ≤ psi (shf V V' s) z z := by
      rcases (le_iff _ _).mp (le_shf_self hV hV' hVV' hsot hVs') with h | h
      · exact psi_le_psi_of (Or.inl h)
      · rw [← h]
    have hshOm : sh V V' (psi s z z) = psi (shf V V' s) z z := by rw [sh_psi_gt hVs, sh_z]
    -- The origin of an injected component specifies which nested prefix is needed.
    have hNestedPart : ∀ n t, t ∈ nestedSubs V n (sub s V) →
        g' ∈ comps u (VDomP.keep V' (sh V V' (sub t V))) → g' ∈ comps u (shf V V' a) := by
      intro n t ht hg
      by_cases he : a = V
      · subst a
        rw [shf_self]
        exact (VDomP.keep_prefix V' (sh V V' (sub t V))).comps hg
      · have hVa' : V < a := lt_of_le_of_ne hVa (Ne.symm he)
        have hp := nestedKeep_of_low hV hV' hVV hsot
          (hVD hVa' s y rfl hVs ht'.1 ht'.2 hhi') n t ht
        unfold shf
        rw [VDomP.add_eq_app_keep, comps_app]
        exact List.mem_append_left _ (hp.comps hg)
    unfold shf at hg'
    rw [VDomP.add_eq_app_keep, comps_app] at hg'
    rcases List.mem_append.mp hg' with hg | hg
    · exact Or.inr (Or.inr ⟨g', VDomP.retained_comps hV hV' hVV ha hsot hVa has hg, le_refl _⟩)
    · rcases comps_sh_levA_keep V V' huV (size (sub s V)) (sub s V) g' (Nat.le_refl _) hg with
        ⟨g, hgA, e⟩ | ⟨g, hgB, e⟩ | ⟨t, ht, hgt⟩
      · rw [e]
        have hgs := comps_sub_sub u s V (compsAN_sub V u _ hgA)
        have hgot : isOT g = true := isOT_of_mem_comps u hsot hgs
        rcases hKG s y rfl hVs _ g hgA with h | h | ⟨m, d, hd, h⟩
        · left
          have := sh_le_sh hV hV' hVV' hgot (isOT_psi_zz hsot) h
          rwa [hshOm] at this
        · right; left
          exact Or.inl (sh_le_sh hV hV' hVV' hgot hBot h)
        · right; right
          have hdot : isOT d = true :=
            isOT_of_mem_comps u (isOT_sub_sfx ha V) (compsAN_sub V u m hd)
          exact ⟨sh V V' d, compsAN_sub_shf hV hV' hVV huV ha hd, sh_le_sh hV hV' hVV' hgot hdot h⟩
      · rw [e]
        have hgs := comps_sub_sub u s V hgB
        rcases hQ' g hgs with h | h | ⟨d, hd, h⟩
        · exact Or.inl (le_trans h hOmS)
        · exact Or.inr (Or.inl (Or.inr ⟨huf, le_trans (InvW.alt2_le_app h) (app_le_sh_app hV hV' hVV hBot hOmS)⟩))
        · rcases hKA d hd with hdd | ⟨d', hd', hdd⟩
          · exact Or.inl (le_trans h (le_trans hdd hOmA))
          · exact Or.inr (Or.inr ⟨d', hd', le_trans h hdd⟩)
      · exact Or.inr (Or.inr ⟨g', hNestedPart _ t ht hgt, le_refl _⟩)
  · exfalso
    rw [sh_psi_le hVs, sh_z] at hcv'
    simp only [psi.injEq] at hcv'
    obtain ⟨rfl, rfl, -⟩ := hcv'
    have h2 : psi (shf V V' a) z z < psi s y z := ht'.2
    rw [T.psi_lt_psi] at h2
    have hfs : shf V V' a ≤ s := by
      rcases h2 with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact le_of_lt h
      · rw [h]
      · rw [h]
    have : V' ≤ V := le_trans (le_shf hV hV' hVV' ha hVa) (le_trans hfs (le_of_not_gt hVs))
    exact absurd hVV (not_lt.mpr this)


/-- Pair the structural nested-prefix residual with the existing KAG2 residual. -/
theorem t2VRAK_KVNested_of {M : Mat} (hVD : T2VRAK VDomNested M) (hAG : T2VRAK KAG2 M) :
    T2VRAK KVNested M :=
  fun r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV =>
    ⟨hVD r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV,
      hAG r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV⟩

end Ytosk

#print axioms Ytosk.qVRAshK_KVNested

#print axioms Ytosk.keep_sh_eq_z_of_moving_head
#print axioms Ytosk.nestedKeep_of_low

namespace Ytosk.V3Main
open T Classical WfExQ1 WfT2X WfAbsW G

theorem t2_small_of_framesNested {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (h2 : TRIO.srow M (M.length - 1) = 2) (hB : T2BelowAtV3U M ρ)
    (hVS : T2SeedFrames QVSF M) (hFC : T2SeedFrames QFC M)
    (hFD : T2CopyK FDshAt M)
    (hSeed : T2VRASeed M) (hPre : T2VRAPre M ρ) (hCopy : T2VRACopyEsc2 M)
    (hVD : T2VRAK VDomNested M) (hAG : T2VRAK KAG2 M) :
    ∀ n, 2 ≤ n → ∀ σ rkN, Cons (expand M n) σ → Rk (expand M n) rkN →
    Good3 (expand M n) σ → PH3cG (expand M n) σ →
      VSmallF (expand M n) σ ∧ FrameClosed (expand M n) σ ∧ VSmallRAll (expand M n) σ := by
  have hl : 2 ≤ M.length := by
    obtain ⟨r, hr⟩ := parLast_of C.S.e00 C.S.r01 C.S.r12 hz
    rw [h2] at hr
    have := par_lt M 2 _ r hr
    omega
  have I := coreW C.S C.I
  have D := C.drop hl
  have I1 := C.pre (M.length - 1) (by omega) (by omega)
  have hag : ∀ τ, Cons (M.take (M.length - 1)) τ →
      Agree (M.take (M.length - 1)) (drop1 M (M.length - 1) rk) τ :=
    fun τ hτ => agree_of_cons I1.cons hτ I1.rank
  have hVSN := vsmallF_expand_t2VV3U hB C.std C.ne I D hz h2
    (fun τ hτ => ⟨good3_congr I1.good (hag τ hτ), vsmallF_of_clField hτ (good3_congr I1.good (hag τ hτ))
      (clField_congr (Q := QVSF) (clField_of_vsmallF I1.cons I1.good I1.vs) (hag τ hτ))⟩) hVS
  have hFCN := frameClosed_expand_t2KV3U hB C.std C.ne I D hz h2
    (fun τ hτ => clField_congr (Q := QFC) I1.fc (hag τ hτ)) hFC hFD
  have hVRA := vsmallRAll_expand_t2V3U2 qVRAshK_KVNested hB C.std C.ne I D hz h2 C.I.vra
    (fun τ hτ => vsmallRAll_congr (hag τ hτ) I1.vra) hSeed hPre hCopy
    (t2VRAK_KVNested_of hVD hAG)
  intro n hn σ _ hCN _ hGN _
  exact ⟨hVSN n (by omega) σ hCN hGN, hFCN n (by omega) σ hCN, hVRA n (by omega) σ hCN⟩

end Ytosk.V3Main

#print axioms Ytosk.V3Main.t2_small_of_framesNested

namespace Ytosk
open T Classical

/-- The visited indices are all strictly above the substitution boundary. -/
theorem nestedSubs_gt (V : T) : ∀ n {x t : T}, t ∈ nestedSubs V n x → V < t
  | 0, _, _, h => by simp [nestedSubs] at h
  | n + 1, z, _, h => by simp [nestedSubs] at h
  | n + 1, psi s y c, t, h => by
    simp only [nestedSubs, List.mem_append] at h
    rcases h with h | h
    · by_cases hVs : V < s
      · rw [if_pos hVs] at h
        simp only [List.mem_cons, List.mem_append] at h
        rcases h with rfl | h | h
        · exact hVs
        · exact nestedSubs_gt V n h
        · exact nestedSubs_gt V n h
      · rw [if_neg hVs] at h; simp at h
    · exact nestedSubs_gt V n h

/-- The refined origin can also name the retained summand itself. -/
theorem comps_sh_levA_nested_summand (V V' : T) {u : T} (huV : u ≤ V)
    (n : Nat) (t g' : T) (hn : size t ≤ n) (hg : g' ∈ comps u (sh V V' t)) :
    (∃ g ∈ compsAN V u n t, g' = sh V V' g) ∨ (∃ g ∈ comps u t, g' = g) ∨
      ∃ s ∈ nestedSubs V n t, ∃ q ∈ summands (VDomP.keep V' (sh V V' (sub s V))), g' ∈ comps u q := by
  rcases comps_sh_levA_keep V V' huV n t g' hn hg with h | h | ⟨s, hs, hg⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨q, hq, hgq⟩ := comps_to_summand hg
    exact Or.inr (Or.inr ⟨s, hs, q, hq, hgq⟩)

end Ytosk

#print axioms Ytosk.comps_sh_levA_nested_summand
