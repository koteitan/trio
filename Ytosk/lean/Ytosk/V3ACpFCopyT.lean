/-
**t = 2: the copy-frame residuals asked only at the rewriting frames (2026-11-15, agent CpF).**

V3ACpFNoKA with one more weakening: both users of the second field `KG2` of `KAG2` (`qVRAshK_KVRA3` and `FDshAt`) read it
after `cv = ψ_s(y)`, `V < s` and the trigger of the frame of `P`.  `KG2T` is `KG2` under these premises.  The input `hN`
(`T2SmallV3`) then follows from three residuals of the copy frames (`hN_of_in3`, `hN_res4`):
- `T2CopyK FDIn`: at a rewriting copy frame with `V < s`, the components of `V′` (levels `≤ f(a)`) and of `V` (levels
  `≤ V`) are dominated in `f(a)`;
- `T2VRAK KG2T`: at a rewriting copy frame with `V < s` and a level `u ≤ V` of the column, the moving components of
  `s − V` are at most `Ω_s`, at most the state, or below a moving component of `a − V`;
- `T2VRACopyEsc3`: the levels of the copy columns.
-/
import Ytosk.V3ACpFNoKA

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **`KG2` at a rewriting frame**: the second field of `KAG2` under the trigger of the frame of `P`. -/
def KG2T (V V' a : T) (Lv : List T) (cv u : T) : Prop :=
  ∀ s y, cv = psi s y z → V < s → lt (spArg a z (sumN Lv)) y = true → lt (psi a z z) (psi s y z) = true →
    ∀ n, ∀ g ∈ compsAN V u n (sub s V),
      g ≤ psi s z z ∨ g ≤ spArg a z (sumN Lv) ∨ ∃ m, ∃ d ∈ compsAN V u m (sub a V), g ≤ d

theorem kG2T_of_KG2 {V V' a : T} {Lv : List T} {cv u : T} (h : KG2 V V' a Lv cv u) : KG2T V V' a Lv cv u :=
  fun s y hcv hVs _ _ => h s y hcv hVs

theorem t2VRAK_KG2T_of_P {M : Mat} (h : T2VRAK KAG2P M) : T2VRAK KG2T M :=
  fun r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV =>
    kG2T_of_KG2 (kG2_of_P (h r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV))

/-- **The frame condition `KVRA6`**: `VDomU`, `KA` and `KG2` asked only when the child rewrites in `P` and its
subscript is above `V`. -/
def KVRA6 (V V' a : T) (Lv : List T) (cv u : T) : Prop :=
  (∀ s y, cv = psi s y z → V < s → lt (spArg a z (sumN Lv)) y = true →
    lt (psi a z z) (psi s y z) = true →
      VDomU V V' a Lv u ∧
        ∀ d ∈ comps u a, d ≤ psi (shf V V' a) z z ∨ ∃ d' ∈ comps u (shf V V' a), d ≤ d') ∧
    KG2T V V' a Lv cv u

/-- **`QVRAt` moves with `σ` under `KVRA6`** (the proof of `qVRAshK_KVRA3`). -/
theorem qVRAshK_KVRA6 : QVRAshK KVRA6 := by
  intro V V' a Lv cv u hV hV' hVV ha hVa hs hp hlev huV hK hQ
  obtain ⟨hVDc, hKG⟩ := hK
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
    obtain ⟨hVD, hKA⟩ := hVDc s y rfl hVs ht1 ht2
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
    -- the components of `V′`
    have hVpart : g' ∈ comps u V' → g' ≤ psi (shf V V' s) z z ∨
        (g' ≤ sh V V' (spArg a z (sumN Lv)) ∨
          (u ≠ shf V V' a ∧ g' ≤ app (sh V V' (spArg a z (sumN Lv))) (psi (shf V V' s) z z))) ∨ ∃ d ∈ comps u (shf V V' a), g' ≤ d := by
      intro h
      rcases hVD g' h with h1 | h1 | h1
      · exact Or.inl (le_trans h1 hOmA)
      · exact Or.inr (Or.inl (Or.inl h1))
      · exact Or.inr (Or.inr h1)
    unfold shf at hg'
    obtain ⟨P, hP, hPs⟩ := add_eq_app_prefix V' (sh V V' (sub s V))
    rw [hP, comps_app] at hg'
    rcases List.mem_append.mp hg' with hg | hg
    · obtain ⟨q, hq, hgq⟩ := comps_to_summand hg
      exact hVpart (comps_of_mem_summands (hPs q hq) hgq)
    · rcases comps_sh_levA V V' huV (size (sub s V)) (sub s V) g' (Nat.le_refl _) hg with
        ⟨g, hgA, e⟩ | ⟨g, hgB, e⟩ | ⟨q, hq, hgq⟩
      · rw [e]
        have hgs := comps_sub_sub u s V (compsAN_sub V u _ hgA)
        have hgot : isOT g = true := isOT_of_mem_comps u hsot hgs
        rcases hKG s y rfl hVs ht1 ht2 _ g hgA with h | h | ⟨m, d, hd, h⟩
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
      · exact hVpart (comps_of_mem_summands hq hgq)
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


/-- **`T2VRAK KVRA6`** at a step of type `t = 2` from `FDIn` and `T2VRAK KG2T`. -/
theorem t2VRAK_KVRA6_of_in {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (h2 : TRIO.srow M (M.length - 1) = 2) (hIn : T2CopyK FDIn M) (hAG : T2VRAK KG2T M) :
    T2VRAK KVRA6 M := by
  have I := coreW C.S C.I
  have hCR := t2CopyResV3 C.std C.ne I hz h2
  intro r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV
  refine ⟨?_, hAG r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV⟩
  intro s y hcv hVs h1 h2'
  obtain ⟨_, _, hV', hVV⟩ := hCR r L hlen hr n hn σ ρP hCN hCP hGP
  have hrP : r < (G2 M r L (n - 1)).length := Nat.lt_of_le_of_lt hri hi
  have hV := hGP.ot_v r hrP
  have ha := hGP.ot_v i hi
  have hVa := v_le_of_le1 (vMono1_of hCP hGP) (i + 1) r i (Nat.lt_succ_self i) hg
  obtain ⟨hDom, hRoot⟩ := hIn r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL s y hcv hVs h1 h2'
  refine ⟨vDomU_of_VDomF hDom
    (not_lt.mpr (le_trans huV (le_trans hVa (le_shf_self hV hV' (le_of_lt hVV) ha hVa)))), fun d hd => ?_⟩
  rcases FDCopy.index_component_forward_or_old_root hV hV' hVV ha hVa hd with ⟨e, he, hde⟩ | ⟨e, he, hde⟩
  · rcases hRoot u huV e he with h | ⟨f, hf, hef⟩
    · exact Or.inl (le_trans hde h)
    · exact Or.inr ⟨f, hf, le_trans hde hef⟩
  · exact Or.inr ⟨e, he, hde⟩

/-- **`T2CopyK FDshAt`** at a step of type `t = 2` from `FDIn`, `T2VRAK KG2T` and `FrameOT` of the expansions
(`t2CopyK_FDshAt_of_in` with the second field of `KAG2` only). -/
theorem t2CopyK_FDshAt_of_in3 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (h2 : TRIO.srow M (M.length - 1) = 2) (hB : T2BelowAtV3U M ρ)
    (hSeedFO : T2SeedFrames QFO M) (hIn : T2CopyK FDIn M) (hAG : T2VRAK KG2T M) :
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
    rcases hK s y hcv hVs htr1 htr2 fuel d hd with h | h | ⟨m, d', hd', _⟩
    · exact Or.inl h
    · exact Or.inr h
    · rw [haV, sub_self_T, compsAN_z] at hd'
      simp at hd'
  exact FDCopyRoot.frameDom_sh_root hV hV' hVV ha hVa hcOT rfl
    (hFOP i hi Lc c R hCL) hVs htr2 hDom hRoot hKG hFD

/-- **The three fields of `M[n]`** (`t2_small_of_framesV3U4`) with the copy residuals `FDIn`, `T2VRACopyEsc3`,
`T2VRAK KG2T`. -/
theorem t2_small_of_frames_in3 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (h2 : TRIO.srow M (M.length - 1) = 2) (hB : T2BelowAtV3U M ρ)
    (hVS : T2SeedFrames QVSF M) (hFC : T2SeedFrames QFC M) (hSeedFO : T2SeedFrames QFO M)
    (hIn : T2CopyK FDIn M)
    (hSeed : T2VRASeed M) (hPre : T2VRAPre M ρ) (hCopy : T2VRACopyEsc3 M) (hAG : T2VRAK KG2T M) :
    ∀ n, 2 ≤ n → ∀ σ rkN, Cons (expand M n) σ → Rk (expand M n) rkN →
    Good3 (expand M n) σ → PH3cG (expand M n) σ →
      VSmallF (expand M n) σ ∧ FrameClosed (expand M n) σ ∧ VSmallRAll (expand M n) σ := by
  have hl : 2 ≤ M.length := len2_of_t2 C hz h2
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
    (fun τ hτ => clField_congr (Q := QFC) I1.fc (hag τ hτ)) hFC
    (t2CopyK_FDshAt_of_in3 C hz h2 hB hSeedFO hIn hAG)
  have hVRA := vsmallRAll_expand_t2V3U3 qVRAshK_KVRA6 hB C.std C.ne I D hz h2 C.I.vra
    (fun τ hτ => vsmallRAll_congr (hag τ hτ) I1.vra) hSeed hPre hCopy
    (t2VRAK_KVRA6_of_in C hz h2 hIn hAG)
  intro n hn σ _ hCN _ hGN _
  exact ⟨hVSN n (by omega) σ hCN hGN, hFCN n (by omega) σ hCN, hVRA n (by omega) σ hCN⟩

/-- **The input `hN`** (`T2SmallV3`) without `hVD`, `hFD`, `hCopy`: from `FDIn`, `T2VRACopyEsc3`, `T2VRAK KG2T`, the
seed residuals, and the facts `T2BelowAtV3U`, `T2SeedFrames QFO`, `SeedVFResV3`, `T2C2Kids` of the chain (the inputs of
`hN_of5` and the input `hFO` of the engines). -/
theorem hN_of_in3 (hBXU : T2AtV3 T2BelowAtV3U)
    (hFO : T2AtV3 (fun M _ => T2SeedFrames QFO M))
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3 M ρ))
    (hK : T2AtV3 (fun M ρ => ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k →
      T2C2Kids M ρ r L q))
    (hQN : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KG2T M))
    (hIn : T2AtV3 (fun M _ => T2CopyK FDIn M))
    (hE3 : T2AtV3 (fun M _ => T2VRACopyEsc3 M)) :
    T2SmallV3 := by
  intro M ρ rk C hz h2
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hS := seed_frames_VFV3 C hz h2 (hVF M ρ rk C hz h2)
  have hVS : T2SeedFrames QVSF M :=
    fun r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl => (hS r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl).1
  have hFC : T2SeedFrames QFC M :=
    fun r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl => (hS r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl).2.2
  have hPre : T2VRAPre M ρ := hPre_of hBXU (fun M ρ rk C hz h2 => (hVF M ρ rk C hz h2).pf) hK M ρ rk C hz h2
  have hSeed : T2VRASeed M :=
    t2VRASeed_ofV3 (hBXU M ρ rk C hz h2) C.std C.ne I C hz h2 C.I.vra (hVF M ρ rk C hz h2).pf
      hPre (hQN M ρ rk C hz h2) (hC M ρ rk C hz h2)
      (fun r L q k hlen hr hq hqr hcl hu =>
        t2C2QKids_of_kids C.std C.ne I hz h2 hlen hr hq hqr (hK M ρ rk C hz h2 r L q k hlen hr hq hqr hcl hu))
  exact t2_small_of_frames_in3 C hz h2 (hBXU M ρ rk C hz h2) hVS hFC (hFO M ρ rk C hz h2)
    (hIn M ρ rk C hz h2) hSeed hPre (hE3 M ρ rk C hz h2) (hAG M ρ rk C hz h2)

/-- **`T2SmallV3`** from the hypotheses `hBXU2`, `hSib3`, `hVF21`, `hK6`, `hC2R4`, `hQNd`, `hSC` of
`translation_order_res30` and the three residuals of the copy frames `FDIn`, `KG2T`, `T2VRACopyEsc3`. -/
theorem hN_res4 (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hKG : T2AtV3 (fun M _ => T2VRAK KG2T M))
    (hIn : T2AtV3 (fun M _ => T2CopyK FDIn M))
    (hE3 : T2AtV3 (fun M _ => T2VRACopyEsc3 M)) :
    T2SmallV3 :=
  hN_of_in3 (chain_hBXU hBXU2) (chain_hFO hK6 hC2R4) (chain_hVF hBXU2 hSib3 hVF21 hK6 hQNd hSC) (chain_hK hK6)
    hQNd hSC hKG hIn hE3

/-- `hN_res4` with the residuals `T2VRACDomT`, `T2VRASeedCLast2` in place of `hSC`. -/
theorem hN_res5 (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hDom : T2AtV3 (fun M ρ => T2VRACDomT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => T2VRASeedCLast2 M ρ))
    (hKG : T2AtV3 (fun M _ => T2VRAK KG2T M))
    (hIn : T2AtV3 (fun M _ => T2CopyK FDIn M))
    (hE3 : T2AtV3 (fun M _ => T2VRACopyEsc3 M)) :
    T2SmallV3 :=
  hN_res4 hBXU2 hSib3 hVF21 hK6 hC2R4 hQNd (hSC_res hBXU2 hSib3 hVF21 hK6 hDom hLast2) hKG hIn hE3

#print axioms qVRAshK_KVRA6
#print axioms t2CopyK_FDshAt_of_in3
#print axioms hN_of_in3
#print axioms hN_res4
#print axioms hN_res5

end Ytosk.ACpF
