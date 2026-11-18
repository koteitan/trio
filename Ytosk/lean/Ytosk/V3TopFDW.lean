/- The weak old-root condition actually used by fd-shift. -/
import Ytosk.V3ACpFChain
import Ytosk.V3TopNested

namespace Ytosk.ACpF
open T Classical FDCopy WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

def FDRootW (V V' a B s : T) : Prop :=
  ∀ u, u ≤ V → ∀ g, (g ∈ comps u B ∨ g ∈ comps u s) → ¬ g ≤ app B (psi s z z) →
    (∃ d ∈ comps u a, g ≤ d ∧ (d ≤ psi (shf V V' a) z z ∨ ∃ e ∈ comps u (shf V V' a), d ≤ e)) ∨
    ∀ e ∈ comps u V, g ≤ e → (e ≤ psi (shf V V' a) z z ∨ ∃ e' ∈ comps u (shf V V' a), e ≤ e')

theorem frameDom_retained_lowW2 {V V' a B s y u g C : T}
    (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V')
    (ha : isOT a = true) (hVa : V ≤ a) (hB : isOT B = true)
    (hc : isOT (psi s y z) = true) (hVs : V < s)
    (ht : psi a z z < psi s y z) (hu : u ≤ V)
    (hR : ¬ g ≤ app B (psi s z z) →
      (∃ d ∈ comps u a, g ≤ d ∧ (d ≤ psi (shf V V' a) z z ∨ ∃ e ∈ comps u (shf V V' a), d ≤ e)) ∨
      ∀ e ∈ comps u V, g ≤ e → (e ≤ psi (shf V V' a) z z ∨ ∃ e' ∈ comps u (shf V V' a), e ≤ e'))
    (hFD : FrameDomW a B s (H s y))
    (hg : g ∈ comps u B ∨ g ∈ comps u s)
    (hBC : sh V V' B < C) (hSC : psi (shf V V' s) z z < C)
    (hWC : app (sh V V' B) (psi (shf V V' s) z z) ≤ C)
    (hCX : C ≤ H (shf V V' s) (sh V V' y)) :
    ∃ d ∈ C :: (comps u C ++ comps u (shf V V' a)), g ≤ d := by
  have hs := isOT_sub hc
  have has : a ≤ s := by simpa only [lev] using lev_le_of_le (le_of_lt ht)
  have hOm : psi (shf V V' a) z z ≤ psi (shf V V' s) z z :=
    psi_le_psi_z (ClShLGuarded.shf_le_right hV hV' hVV ha hVa has)
  have cap : ∀ d, (d ≤ psi (shf V V' a) z z ∨ ∃ e ∈ comps u (shf V V' a), d ≤ e) → g ≤ d →
      ∃ e ∈ C :: (comps u C ++ comps u (shf V V' a)), g ≤ e := by
    intro d hd hgd
    rcases hd with hd | ⟨e, he, hde⟩
    · exact ⟨C, List.mem_cons_self, le_trans hgd (le_trans hd (le_trans hOm (le_of_lt hSC)))⟩
    · exact ⟨e, List.mem_cons_of_mem _ (List.mem_append_right _ he), le_trans hgd hde⟩
  let E := app B (psi s z z)
  let M := if E < psi s z z then psi s z z else E
  have hE : ClShLGuarded.HeadsOT E := ClShLGuarded.headsOT_app
    (ClShLGuarded.headsOT_of_ot hB) (ClShLGuarded.headsOT_of_ot (isOT_psi_zz hs))
  have hM : ClShLGuarded.HeadsOT M := by
    dsimp [M]; split
    · exact ClShLGuarded.headsOT_of_ot (isOT_psi_zz hs)
    · exact hE
  have hEM : E ≤ M := by
    dsimp [M]; split
    · exact le_of_lt ‹E < psi s z z›
    · exact le_refl _
  have hSM : psi s z z ≤ M := by
    dsimp [M]; split
    · exact le_refl _
    · exact not_lt.mp ‹¬ E < psi s z z›
  have hBM : B < M := lt_of_lt_of_le (lt_app_of (by simp)) hEM
  have hshOm : sh V V' (psi s z z) = psi (shf V V' s) z z := by rw [sh_psi_gt hVs, sh_z]
  have hMC : sh V V' M ≤ C := by
    dsimp [M]; split
    · rw [hshOm]; exact le_of_lt hSC
    · simpa only [E, sh_app, hshOm] using hWC
  by_cases hgE : g ≤ app B (psi s z z)
  · exact ⟨C, List.mem_cons_self, le_trans hgE
      (le_trans hEM (le_trans (heads_le_sh hV hV' hVV hM) hMC))⟩
  have hR' := hR hgE
  by_cases hParent : ∃ d ∈ comps u a, g ≤ d
  · rcases hR' with ⟨d, hd, hgd, hDom⟩ | hRoot
    · exact cap d hDom hgd
    · obtain ⟨d, hd, hgd⟩ := hParent
      rcases index_component_forward_or_old_root hV hV' hVV ha hVa hd with
          ⟨e, he, hde⟩ | ⟨e, he, hde⟩
      · exact cap e (hRoot e he (le_trans hgd hde)) (le_trans hgd hde)
      · exact cap e (Or.inr ⟨e, he, le_refl _⟩) (le_trans hgd hde)
  have hRoot : ∀ e ∈ comps u V, g ≤ e →
      e ≤ psi (shf V V' a) z z ∨ ∃ e' ∈ comps u (shf V V' a), e ≤ e' := by
    rcases hR' with ⟨d, hd, hgd, _⟩ | hRoot
    · exact False.elim (hParent ⟨d, hd, hgd⟩)
    · exact hRoot
  have hCX' : C ≤ sh V V' (H s y) := by rwa [sh_H hV hV' hVV hc hVs]
  rcases (le_iff _ _).mp hMC with hMC | hMC
  · have hP : PersistentArg u g M (H s y) := by
      intro c hMc hcX
      obtain ⟨d, hd, hgd⟩ := hFD u (not_lt.mpr (le_trans hu hVa)) c
        (lt_trans hBM hMc) (lt_of_le_of_lt hSM hMc) (le_trans hEM (le_of_lt hMc)) hcX g hg
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨d, List.mem_cons_self, hgd⟩
      · rcases List.mem_append.mp hd with hd | hd
        · exact ⟨d, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd), hgd⟩
        · exact False.elim (hParent ⟨d, hd, hgd⟩)
    rcases persistentArg_sh_heads hV hV' hVV hu hM (isOT_arg (ClShLGuarded.isOT_H_self hc)) hP with
        ⟨e, he, hge⟩ | hP'
    · exact cap e (hRoot e he hge) hge
    · obtain ⟨d, hd, hgd⟩ := hP' C hMC hCX'
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨d, List.mem_cons_self, hgd⟩
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact ⟨C, List.mem_cons_self, le_trans hgd (z_le _)⟩
        · exact ⟨d, List.mem_cons_of_mem _ (List.mem_append_left _ hd), hgd⟩
  · have hMX : M ≤ H s y := by
      by_contra hn
      exact not_lt_of_ge (by rw [hMC]; exact hCX')
        (ClShLGuarded.sh_lt_right hV hV' hVV
          (isOT_arg (ClShLGuarded.isOT_H_self hc)) (lt_of_not_ge hn))
    have hSM' : psi s z z < M := by
      by_contra hn
      have hh := ClShLGuarded.sh_le_right_heads hV hV' hVV hM (not_lt.mp hn)
      rw [hMC, hshOm] at hh
      exact not_lt_of_ge hh hSC
    obtain ⟨d, hd, hgd⟩ := hFD u (not_lt.mpr (le_trans hu hVa)) M hBM hSM' hEM hMX g hg
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨C, List.mem_cons_self, le_trans hgd (by rw [← hMC]; exact heads_le_sh hV hV' hVV hM)⟩
    · rcases List.mem_append.mp hd with hd | hd
      · rcases component_forward_heads hV hV' hVV hM d hd with ⟨e, he, hde⟩ | ⟨e, he, hde⟩
        · exact cap e (hRoot e he (le_trans hgd hde)) (le_trans hgd hde)
        · rw [hMC] at he
          exact ⟨e, List.mem_cons_of_mem _ (List.mem_append_left _ he), le_trans hgd hde⟩
      · exact False.elim (hParent ⟨d, hd, hgd⟩)

theorem frameDom_sh_rootW {V V' a B s y : T} {Lv : List T}
    (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V')
    (ha : isOT a = true) (hVa : V ≤ a) (hc : isOT (psi s y z) = true)
    (hBeq : B = spArg a z (sumN Lv)) (hFO : isOT (psi a B z) = true)
    (hVs : V < s) (ht : psi a z z < psi s y z)
    (hVD : VDomF V V' a)
    (hRW : FDRootW V V' a B s)
    (hKG : a = V → ∀ n d, d ∈ compsAN V V n (sub s V) →
      d ≤ psi s z z ∨ d ≤ B)
    (hFD : FrameDomW a B s (H s y)) :
    FrameDomW (shf V V' a) (sh V V' B) (shf V V' s)
      (H (shf V V' s) (sh V V' y)) := by
  have hs := isOT_sub hc
  have hB := isOT_arg hFO
  have hsfx := isOT_sub_sfx hs V
  have has : a ≤ s := by simpa only [lev] using lev_le_of_le (le_of_lt ht)
  have hOm : psi (shf V V' a) z z ≤ psi (shf V V' s) z z :=
    psi_le_psi_z (ClShLGuarded.shf_le_right hV hV' hVV ha hVa has)
  have hshOm : sh V V' (psi s z z) = psi (shf V V' s) z z := by
    rw [sh_psi_gt hVs, sh_z]
  intro u hu C hBC hSC hWC hCX g hg
  have hua : u ≤ shf V V' a := not_lt.mp hu
  have smallB : ∀ d, d ≤ sh V V' B →
      ∃ e ∈ C :: (comps u C ++ comps u (shf V V' a)), d ≤ e :=
    fun d hd => ⟨C, List.mem_cons_self, le_trans hd (le_of_lt hBC)⟩
  have smallS : ∀ d, d ≤ psi (shf V V' s) z z →
      ∃ e ∈ C :: (comps u C ++ comps u (shf V V' a)), d ≤ e :=
    fun d hd => ⟨C, List.mem_cons_self, le_trans hd (le_of_lt hSC)⟩
  have introduced : ∀ d ∈ comps u V',
      ∃ e ∈ C :: (comps u C ++ comps u (shf V V' a)), d ≤ e := by
    intro d hd
    rcases hVD u hu d hd with h | ⟨e, he, hde⟩
    · exact smallS d (le_trans h hOm)
    · exact ⟨e, List.mem_cons_of_mem _ (List.mem_append_right _ he), hde⟩
  have matched : ∀ w d, isOT w = true → V < w → w ≤ a → u ≤ shf V V' w →
      (d ∈ comps w B ∨ d ∈ comps w s) →
      ∃ e ∈ C :: (comps u C ++ comps u (shf V V' a)), sh V V' d ≤ e := by
    intro w d hw hVw hwa huw hd
    exact frameDom_copy_high_componentW hV hV' hVV ha hB hc hVs hw hVw hwa huw hFD hd hBC hSC hWC hCX
  have kgImage : ∀ w, w ≤ V → (u ≤ V ∨ a = V) → ∀ n d, d ∈ compsAN V w n (sub s V) →
      ∃ e ∈ C :: (comps u C ++ comps u (shf V V' a)), sh V V' d ≤ e := by
    intro w hw hsmall n d hd
    by_cases haV : a = V
    · have hdV : d ∈ compsAN V V n (sub s V) := by
        rw [← ClShLGuarded.compsAN_level_eq
          (le_trans hw (le_of_lt (lt_succ_self V))) (le_of_lt (lt_succ_self V)) n (sub s V)]
        exact hd
      have hdo := isOT_of_mem_comps w hsfx (compsAN_sub V w n hd)
      rcases hKG haV n d hdV with h | h
      · apply smallS
        rw [← hshOm]
        exact sh_le_sh hV hV' (le_of_lt hVV) hdo (isOT_psi_zz hs) h
      · exact smallB _ (sh_le_sh hV hV' (le_of_lt hVV) hdo hB h)
    · have hVa' : V < a := lt_of_le_of_ne hVa (Ne.symm haV)
      have huV : u ≤ V := hsmall.resolve_right haV
      have hd' : d ∈ comps (succ V) s := by
        apply comps_sub_sub (succ V) s V
        apply compsAN_sub V (succ V) n
        rw [← ClShLGuarded.compsAN_level_eq
          (le_trans hw (le_of_lt (lt_succ_self V))) (le_refl (succ V)) n (sub s V)]
        exact hd
      exact matched (succ V) d (isOT_succ hV) (lt_succ_self V) (succ_le_of_lt hVa')
        (le_trans huV (le_trans (le_of_lt (lt_succ_self V))
          (le_shf_self hV hV' (le_of_lt hVV) (isOT_succ hV) (le_of_lt (lt_succ_self V)))))
        (Or.inr hd')
  by_cases hVu : V < u
  · rcases hg with hg | hg
    · rcases (le_iff _ _).mp hVa with hVa | hVa
      · rcases ClShLGuarded.component_raise_to_matched hV hV' hVV hVu (size B)
            (le_refl _) hB ha hVa hua hg with ⟨w, hw, hVw, hwa, huw, hgw⟩ | hg
        · obtain ⟨d, hd, rfl⟩ := comps_sh hV hV' hVV hw (le_of_lt hVw) hB g hgw
          exact matched w d hw hVw hwa huw (Or.inl hd)
        · exact introduced g hg
      · subst a
        rcases ClShLGuarded.components_above_cut V V' hVu (size B) (le_refl _) hg with
            ⟨d, hd, rfl⟩ | hg
        · have hdV := comps_mono (le_of_lt (lt_succ_self V)) hd
          exact smallB _ (le_of_lt (sh_lt_sh hV hV' (le_of_lt hVV)
            (isOT_of_mem_comps V hB hdV) hB (comps_lt hFO d hdV)))
        · exact introduced g hg
    · unfold shf at hg
      rcases comps_add u V' (sh V V' (sub s V)) g hg with hg | hg
      · exact introduced g hg
      · rcases (le_iff _ _).mp hVa with hVa | hVa
        · rcases ClShLGuarded.component_raise_to_matched hV hV' hVV hVu (size (sub s V))
              (le_refl _) hsfx ha hVa hua hg with ⟨w, hw, hVw, hwa, huw, hgw⟩ | hg
          · obtain ⟨d, hd, rfl⟩ := comps_sh hV hV' hVV hw (le_of_lt hVw) hsfx g hgw
            exact matched w d hw hVw hwa huw (Or.inr (comps_sub_sub w s V hd))
          · exact introduced g hg
        · subst a
          rcases ClShLGuarded.components_above_cut V V' hVu (size (sub s V)) (le_refl _) hg with
              ⟨d, hd, rfl⟩ | hg
          · exact kgImage V (le_refl _) (Or.inr rfl) (size (sub s V)) d
              (comps_above_mem_AN hV _ _ (le_refl _) d hd)
          · exact introduced g hg
  · have huV : u ≤ V := not_lt.mp hVu
    have retained : ∀ d, (d ∈ comps u B ∨ d ∈ comps u s) →
        ∃ e ∈ C :: (comps u C ++ comps u (shf V V' a)), d ≤ e := by
      intro d hd
      exact frameDom_retained_lowW2 hV hV' hVV ha hVa hB hc hVs ht huV
        (hRW u huV d hd) hFD hd hBC hSC hWC hCX
    rcases hg with hg | hg
    · rcases comps_sh_levA V V' huV (size B) B g (le_refl _) hg with
          ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨q, hq, hgq⟩
      · rcases (le_iff _ _).mp hVa with hVa | hVa
        · have hd' : d ∈ comps (succ V) B := by
            apply compsAN_sub V (succ V) (size B)
            rw [← ClShLGuarded.compsAN_level_eq
              (le_trans huV (le_of_lt (lt_succ_self V))) (le_refl (succ V)) (size B) B]
            exact hd
          exact matched (succ V) d (isOT_succ hV) (lt_succ_self V) (succ_le_of_lt hVa)
            (le_trans huV (le_trans (le_of_lt (lt_succ_self V))
              (le_shf_self hV hV' (le_of_lt hVV) (isOT_succ hV) (le_of_lt (lt_succ_self V)))))
            (Or.inl hd')
        · subst a
          exact smallB _ (le_of_lt (ClShLGuarded.moving_root_bound_of_frameOT
            hV hV' hVV hFO huV hd))
      · exact retained g (Or.inl hd)
      · exact introduced g (comps_of_mem_summands hq hgq)
    · unfold shf at hg
      rcases comps_add u V' (sh V V' (sub s V)) g hg with hg | hg
      · exact introduced g hg
      · rcases comps_sh_levA V V' huV (size (sub s V)) (sub s V) g (le_refl _) hg with
            ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨q, hq, hgq⟩
        · exact kgImage u huV (Or.inl huV) (size (sub s V)) d hd
        · exact retained g (Or.inr (comps_sub_sub u s V hd))
        · exact introduced g (comps_of_mem_summands hq hgq)

def FDInW (V V' a : T) (Lv : List T) (cv : T) : Prop :=
  ∀ s y, cv = psi s y z → V < s → lt (spArg a z (sumN Lv)) y = true →
    lt (psi a z z) (psi s y z) = true →
    VDomF V V' a ∧ FDRootW V V' a (spArg a z (sumN Lv)) s

theorem fdInW_of_in {V V' a : T} {Lv : List T} {cv : T}
    (h : FDIn V V' a Lv cv) : FDInW V V' a Lv cv := by
  intro s y hcv hVs htr1 htr2
  obtain ⟨hVD, hRoot⟩ := h s y hcv hVs htr1 htr2
  refine ⟨hVD, ?_⟩
  intro u hu g hg hlarge
  exact Or.inr (fun e he _ => hRoot u hu e he)

theorem t2CopyK_FDshAt_of_inW {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (h2 : TRIO.srow M (M.length - 1) = 2) (hB : T2BelowAtV3U M ρ)
    (hSeedFO : T2SeedFrames QFO M) (hIn : T2CopyK FDInW M) (hAG : T2VRAK KAG2 M) :
    T2CopyK FDshAt M := by
  have hM := C.std
  have hS := C.ne
  have hl : 2 ≤ M.length := len2_of_t2 C hz h2
  have I := coreW C.S C.I
  have D := C.drop hl
  have I1 := C.pre (M.length - 1) (by omega) (by omega)
  have hT : ∀ τ, Cons (M.take (M.length - 1)) τ → FrameOT (M.take (M.length - 1)) τ :=
    fun τ hτ => clField_congr (Q := QFO) I1.fo (agree_of_cons I1.cons hτ I1.rank)
  have hF := frameOT_expand_t2V3U hB hM hS I D hz h2 hT hSeedFO
  have hCR := t2CopyResV3 hM hS I hz h2
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  intro r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL
  change Cons (G2 M r L n) σ at hCN
  change Cons (G2 M r L (n - 1)) ρP at hCP
  change Good3 (G2 M r L (n - 1)) ρP at hGP
  change i < (G2 M r L (n - 1)).length at hi
  change TRIO.le1 (G2 M r L (n - 1)) r i at hg
  change CL (G2 M r L (n - 1)) i = Lc ++ c :: R at hCL
  have hx : M.length - 1 = r + L := by omega
  have hexp : ∀ m, expand M m = G2 M r L m := by
    intro m
    have h := expand_eq_gexp M m hl hzT (by rw [h2, hx]; exact hr)
    rw [h2, hx] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  have hc : c ∈ CL (G2 M r L (n - 1)) i := by rw [hCL]; simp
  have hFOP : FrameOT (G2 M r L (n - 1)) ρP := by
    rw [← hexp (n - 1)] at hCP ⊢
    exact hF (n - 1) (by omega) ρP hCP
  obtain ⟨_hKV, _hBase, hV', hVV⟩ := hCR r L hlen hr n hn σ ρP hCN hCP hGP
  have hrP : r < (G2 M r L (n - 1)).length := Nat.lt_of_le_of_lt hri hi
  have hV := hGP.ot_v r hrP
  have ha := hGP.ot_v i hi
  have hVa := v_le_of_le1 (vMono1_of hCP hGP) (i + 1) r i (Nat.lt_succ_self i) hg
  intro s y hcv hVs htr1 htr2 hFD
  obtain ⟨hDom, hRoot⟩ := hIn r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL s y hcv hVs htr1 htr2
  have hcOT : isOT (psi s y z) = true := by
    rw [← hcv]
    exact hGP.ot_o c (mem_children (cl_mem_children hc)).2
  have hKG : ρP.v i = ρP.v r → ∀ fuel d,
      d ∈ compsAN (ρP.v r) (ρP.v r) fuel (sub s (ρP.v r)) →
      d ≤ psi s z z ∨ d ≤ spArg (ρP.v i) z (sumN (Lc.map ρP.o)) := by
    intro haV fuel d hd
    have hK := hAG r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL
      (ρP.v r) (Or.inl haV.symm) (le_refl _)
    rcases hK.2 s y hcv hVs fuel d hd with h | h | ⟨m, d', hd', _⟩
    · exact Or.inl h
    · exact Or.inr h
    · rw [haV, sub_self_T, compsAN_z] at hd'
      simp at hd'
  exact frameDom_sh_rootW hV hV' hVV ha hVa hcOT rfl
    (hFOP i hi Lc c R hCL) hVs htr2 hDom hRoot hKG hFD

theorem hFD_of_inW (hBXU : T2AtV3 T2BelowAtV3U)
    (hFO : T2AtV3 (fun M _ => T2SeedFrames QFO M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))
    (hIn : T2AtV3 (fun M _ => T2CopyK FDInW M)) :
    T2AtV3 (fun M _ => T2CopyK FDshAt M) :=
  fun M ρ rk C hz h2 => t2CopyK_FDshAt_of_inW C hz h2 (hBXU M ρ rk C hz h2) (hFO M ρ rk C hz h2)
    (hIn M ρ rk C hz h2) (t2VRAK_KAG2_of_P (hAGP M ρ rk C hz h2))

theorem hFD_resW (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))
    (hIn : T2AtV3 (fun M _ => T2CopyK FDInW M)) :
    T2AtV3 (fun M _ => T2CopyK FDshAt M) :=
  hFD_of_inW (chain_hBXU hBXU2) (chain_hFO hK6 hC2R4) hAGP hIn

end Ytosk.ACpF

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G ACpF
section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22Q M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hIn : T2AtV3 (fun M _ => T2CopyK FDInW M))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomNested M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hIn hSC hCopy hVD hAGP


theorem translation_order_res36
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res35 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4
    (hFD_resW hBXU2 AQS.hK6_holds hC2R4 hAGP hIn) hSC hCopy hVD hAGP hA hB hAS hBE hlt

theorem translation_surj_res46
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res45 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4
    (hFD_resW hBXU2 AQS.hK6_holds hC2R4 hAGP hIn) hSC hCopy hVD hAGP hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.frameDom_sh_rootW
#print axioms Ytosk.ACpF.fdInW_of_in
#print axioms Ytosk.ACpF.hFD_resW
#print axioms Ytosk.V3Main.SeedPF.translation_order_res36
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res46
