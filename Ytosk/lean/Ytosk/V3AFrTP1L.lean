/-
**frame-holds (agents/std-has-inv/frame-holds): `TP1` at the seed from `PH3cG` and the limit leaves at the seed.**

`t1_main_vlocSX3L`: `WfQnA18.t1_main_vlocSX3` with `TP1C M ρ` replaced by `PH3cG M ρ` (a carried field of
`Inv3V3`) and the condition on the limit leaves of a cut at the seed, at the frames of `D` only:
`s < fsD(k, seed)`. The proof is that of `t1_main_vlocSX3`; the persistence `hW` is derived as in
`tp1C_of_ph3cG` (`lt_fsD_of_kindG`, `cutNSG_ltG`) with the index `seed`: the successor leaves are below
`ψ_μ(1) ≤ seed` (`seed_ge_one`), the limit leaves are the hypothesis.
- `TP1LeafS`: that hypothesis as a field of the last-column frame; `QNFrameInputsL` = `TP1LeafS`, `TPLoSX`,
  `AbsDSX`, `AbsUS`; `qn_carrierV3_of_inputsL`.
- `tp1LeafS_of_pfx`: the shape form `TP1LeafPfx` gives `TP1LeafS` when the seed is not `0`.
-/
import Ytosk.V3AFrTP1S

namespace Ytosk.AFr
open T Ytosk Ytosk.WfQnE3 Ytosk.WfBad Ytosk.WfQnE2 Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.V3Main

section

theorem t1_main_vlocSX3L {M : Mat} {r L d0 : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hd0e : entry M 0 (r + L) = entry M 0 r + d0)
    (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
    (hR12 : R12 M) (hBE : BumpE2 M) (hR01 : R01 M) (h00 : entry M 0 0 = 0)
    (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0) (hqr : par M 0 (r + L) ≠ some r)
    {ρ : Valn} {rkM : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    (hVS : VSmallF M ρ) (hF : FrameClosed M ρ) (hFO : FrameOT M ρ) (hPH : PH3cG M ρ)
    (hLeafS : ∀ i (Lc : List Nat) (c : Nat) (R : List Nat), i < r + L → DepX M (r + L) true i →
      CL M i = Lc ++ c :: R → DepX M (r + L) true c → ∀ s y, ρ.o c = psi s y z → stB ρ i Lc ≠ z →
      lt (stB ρ i Lc) y = true → lt (psi (ρ.v i) z z) (psi s y z) = true →
      (split y (psi (succ s) z z)).2 = z → OHole y →
      ∀ k, CPairG s (stB ρ i Lc) y s k → isSucc k = false → OHole k → s < k →
        s < fsD k ((drop1 M (r + L) rkM).o r))
    (hTPLX : TPLoSX M ρ rkM) (hADX : AbsDSX M ρ rkM) (hAUS : AbsUS M ρ rkM)
    (hKD : BumpKidsDec M ρ) (hTD : BumpTermDec M ρ) (hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rkM) i ∧ PV2 M ρ (drop1 M (r + L) rkM) i)
    (hne : (drop1 M (r + L) rkM).o r ≠ ρ.o r)
    {μ br vr : T} (hμr : μ = vr) (hro : ρ.o r = psi vr br z)
    (hsM : ∀ i ∈ roots M, Single (ρ.o i)) (hpM : ((roots M).map ρ.o).Pairwise (fun a b => b ≤ a))
    (hG1 : Good3 (M.take (r + L)) (drop1 M (r + L) rkM))
    -- the residuals of the bad closure
    (hin : ∀ m, WfQnH3.TPLoSXIn M ρ r μ (gamS μ br ((drop1 M (r + L) rkM).o r) m))
    (hVlt : ∀ m i, BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m) i → vOpt ρ (par M 1 i) < ρ.o r)
    (hBr : ∀ m i, BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m) i → i < r)
    (hKr : ∀ m i, BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m) i → ∀ j ∈ children M i,
      col M j = bump M i → ∀ k ∈ children M j, DepX M (r + L) true k → r ≤ k)
    (hRwin : ∀ m i, BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m) i →
      ∀ q ∈ summands (vOpt ρ (par M 1 i)), ¬ q < fsD (ρ.o r) (gamS μ br ((drop1 M (r + L) rkM).o r) m) → q < ρ.o r →
        Lhd z q (ρ.o r))
    (hRest : WfQnA15.ResT1Bv M r L d0 ρ μ br ((drop1 M (r + L) rkM).o r)
      (fun n => BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) (n - 2))))
    (Pn : Mat → Valn → Prop) (hP1 : Pn (M.take (r + L)) (drop1 M (r + L) rkM))
    (hPsB : WfQnA8.StepT1B Pn M r L d0 ρ μ br ((drop1 M (r + L) rkM).o r)
      (fun n => BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) (n - 2)))) :
    ∀ n, 2 ≤ n → ∃ ρN rkN, Cons (TRIO.gexp M r L d0 0 n) ρN ∧ Rk (TRIO.gexp M r L d0 0 n) rkN ∧
      Good3 (TRIO.gexp M r L d0 0 n) ρN ∧ Pn (TRIO.gexp M r L d0 0 n) ρN ∧
      isOT (root (TRIO.gexp M r L d0 0 n) ρN) = true ∧ root (TRIO.gexp M r L d0 0 n) ρN < root M ρ := by
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hrx : r < r + L := by omega
  have hrM : r < M.length := by omega
  have hvr : ρ.v r = vr := by
    obtain ⟨y0, hy0⟩ := o_psi_sub hC hrM
    rw [hro] at hy0; simp only [psi.injEq] at hy0
    rw [hy0.1, sf_ot (hG.ot_v r hrM)]
  have hF1 : ∀ i, r < i → i < r + L → DepX M (r + L) true i → ¬ DepX M (r + L) false i →
      lt μ (ρ.v i) = true := by
    intro i h2 h3 h4 h5
    rw [hμr, ← hvr]
    exact hF1_t1 hlen hR0 hZ2 hSD hZ1 hUAT hUAB h1 hC hG hRM i h2 h3 h4 h5
  have hox : ρ.o (r + L) = psi (succ μ) z z := by
    rw [o_last_t1 hlen hC hG h1 (by have := par1_entry_lt h1; omega) hx2, hvr, hμr]
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  have hOS := hOS_t1 hlen hR0 hZ2 hSD hZ1 hUAT hUAB hx2 hq
  -- the base `M.take x`
  have hcnt := hcnt_t1 hlen hR0 hZ2 hSD hZ1 hUAT
  have hRk1 : Rk (M.take (r + L)) rkM := rk_take (by omega) hRM hcnt
  have hC1 : Cons (M.take (r + L)) (drop1 M (r + L) rkM) := cons_of_rk hRk1
  have hpath := hpath_of_par1 h1 hA (by omega)
  have hv1r : (drop1 M (r + L) rkM).v r = ρ.v r :=
    base_v_r hlen hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC1 hRk1 hA (by omega) hqr hpath
  have hv1 : (drop1 M (r + L) rkM).v r = μ := by rw [hv1r, hvr, hμr]
  have hotv : ∀ i, i < r + L → isOT ((drop1 M (r + L) rkM).v i) = true :=
    fun i hi => (hdrop i hi).2.2
  have hoto : ∀ i, i < r + L → isOT ((drop1 M (r + L) rkM).o i) = true :=
    fun i hi => (hdrop i hi).1.2.1
  -- the seed
  obtain ⟨σ, hs, hσz, hσge⟩ := seed_arg_ge hlen hR0 hZ2 hSD hZ1 hUAB h1 hqr hC1 hRk1 hotv hoto hv1
  have hsot : isOT (psi μ σ z) = true := by rw [← hs]; exact hoto r hrx
  obtain ⟨hseedΩ, hseedfix⟩ := seed_fix hsot hσz hσge
  rw [← hs] at hseedΩ hseedfix
  -- `b_r`
  have hcof0 := t1_cof0 hlen hR0 hZ2 hSD hZ1 hUAT hUAB hx2 hq hC hG hKD hTD hox hF1 hOS
  have hcof : ∀ b i, DepX M (r + L) b i → r < i → (i < r + L ∨ (i = r + L ∧ b = true)) →
      cof (valB ρ b i) = .big μ := fun b i hD hri hp => (hcof0 b i hD hri hp).1
  obtain ⟨hcb, hbr⟩ := hcb_of_cof hlen hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hOS hcof h1 hx2 hqr hR12 hBE hro
  have hbrl := last_br_of_cof hlen hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hOS hcof h1 hx2 hqr hR12 hBE hro
  have hrot : isOT (psi vr br z) = true := by rw [← hro]; exact hG.ot_o r hrM
  have hμ : ¬ lt μ vr = true := by rw [hμr]; exact lt_irrefl' _
  -- the seed condition
  obtain ⟨hlhd0, _⟩ := base_seed hlen hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC1 hRk1 hrx (hdrop r hrx).1 hv1r hne
  have hlhd : Lhd z (psi μ σ z) (psi μ br z) := by
    rw [← hs]; rw [hro, ← hμr] at hlhd0; exact hlhd0
  have hσb : σ < br := by
    have := hlhd.1; rw [psi_lt_psi_z_iff] at this
    rcases this with h | ⟨_, h⟩
    · exact absurd h (lt_irrefl' _)
    · exact h
  have hS : ∀ a', ¬ lt vr a' = true → isOT (psi a' br z) = true →
      SeedOK a' br μ ((drop1 M (r + L) rkM).o r) := by
    intro a' ha' hot'
    rw [hs]
    exact seedOK_of_lhd_top hot' hcb (by rw [hμr]; exact ha') hsot hσb hlhd
  have hHx : HoleT μ br vr (ρ.o (r + L)) := Or.inl (by rw [hox]; exact cof_omega_succ μ)
  have hS2 := hS2_t1 hR0 hA (by omega)
  have hS3 := hS3_t1 h1 hA (by omega) hlen hR0 hZ2 hSD hZ1
  have hlast : M.length - 1 = r + L := by omega
  have hroμ : ρ.o r = psi μ br z := by simpa only [← hμr] using hro
  have hseedle : ∀ m, (drop1 M (r + L) rkM).o r ≤
      gamS μ br ((drop1 M (r + L) rkM).o r) m := by
    intro m
    induction m with
    | zero => exact le_refl _
    | succ m ih => exact le_trans ih (gamS_mono hrot hcb hμ (hS vr (lt_irrefl' _) hrot) m).le
  -- `VLocal` off the closure, at every level
  have hVm : ∀ m i, i < r + L → DepX M (r + L) false i →
      ¬ DepXB M (BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m)) false i →
      VLocal M (r + L) ρ (gamS μ br ((drop1 M (r + L) rkM).o r) m) μ i := by
    intro m
    have hζfix := gamS_fix hrot hcb hμ (hS vr (lt_irrefl' _) hrot) hbrl hseedfix hseedΩ m
    have hζΩ := gamS_ge_omfix (isOT_arg hrot) hcb hbrl hseedΩ m
    have hok : ∀ t, isOT t = true → HoleT μ br vr t →
        isOT (fsD t (gamS μ br ((drop1 M (r + L) rkM).o r) m)) = true ∧
        fsD t (gamS μ br ((drop1 M (r + L) rkM).o r) m) < t :=
      fun t hot hH => hok_of_holeT hrot hcb hμ hS hot hH m
    have hADζ := WfQnE2.hADζX_of_absDSX hADX (by simpa only [hlast] using h1)
      (by simpa only [hlast] using hqr) (by simpa only [hlast] using hx2) hroμ
      (by simpa only [hlast] using hseedle m)
    have hAUζ := hAUζ_of_absUS hAUS (by simpa only [hlast] using h1)
      (by simpa only [hlast] using hqr) (by simpa only [hlast] using hx2) hroμ
      (by simpa only [hlast] using hseedle m)
    have hTPLc := WfQnH3.tplB_of_tpLoSX hTPLX (hin m) (by simpa only [hlast] using h1)
      (by simpa only [hlast] using hqr) (by simpa only [hlast] using hx2) hroμ (by simpa only [hlast] using hox)
      (by simpa only [hlast] using hseedle m)
    simp only [hlast] at hADζ hAUζ hTPLc
    cases m with
    | zero =>
      exact WfQnH2.vlocal_t1_atXB (X := σ) hlen hR0 hZ2 hSD hZ1 hUAT hUAB hx2 hq hC hG hKD hTD
        hrx hA hro hcb hμr hbr hHx hF1 hOS hS2 hS3 hTPLc hAUζ hbrl hs hσz hζfix hζΩ hok hADζ rfl
    | succ m =>
      have hne' : gamS μ br ((drop1 M (r + L) rkM).o r) m ≠ z := by
        intro h
        have := gamS_ge_omfix (isOT_arg hrot) hcb hbrl hseedΩ m
        rw [h] at this
        exact T.not_lt_z _ (lt_of_lt_of_le (T.z_lt_psi _ _ _) this)
      exact WfQnH2.vlocal_t1_atXB (X := fs br (gamS μ br ((drop1 M (r + L) rkM).o r) m)) hlen hR0 hZ2 hSD
        hZ1 hUAT hUAB hx2 hq hC hG hKD hTD hrx hA hro hcb hμr hbr hHx hF1 hOS hS2 hS3
        hTPLc hAUζ hbrl rfl (fs_ne_z_big hcb hne') hζfix hζΩ hok hADζ rfl
  have hTPLm : ∀ m, WfQnH3.TPLB M (r + L) ρ (BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m)) μ
      (gamS μ br ((drop1 M (r + L) rkM).o r) m) := by
    intro m
    have hTPLc := WfQnH3.tplB_of_tpLoSX hTPLX (hin m) (by simpa only [hlast] using h1)
      (by simpa only [hlast] using hqr) (by simpa only [hlast] using hx2) hroμ (by simpa only [hlast] using hox)
      (by simpa only [hlast] using hseedle m)
    simpa only [hlast] using hTPLc
  -- (W) from TP1 (no `VLocal`)
  have hseed1 := seed_ge_one hlen hR0 hZ2 hSD hZ1 hUAB h1 hqr hC1 hv1
    (by rw [hμr, ← hvr]; exact hG.ot_v r hrM)
  have hH0 := WfQnH3.hole0 hlen hR0 hZ2 hSD hZ1 hUAT hUAB hx2 hq hC hG hKD hTD hrx hA hro hcb hμr hbr hox
    hF1 hOS hS2 hS3
  have hW : ∀ m i L' c R, i < r + L → DepX M (r + L) true i → children M i = L' ++ c :: R → Counted M i c →
      DepX M (r + L) true c → ∀ s y, ρ.o c = psi s y z → lt (preState M ρ i L') y = true →
      lt (psi (ρ.v i) z z) (psi s y z) = true →
      lt (preState M ρ i L') (fsD y (gamS μ br ((drop1 M (r + L) rkM).o r) m)) = true := by
    intro m i L' c R hi hdi hch hcnt hdc s y hcv hlt1 hlt2
    have hcM : c ∈ children M i := by rw [hch]; simp
    have hcl := (mem_children hcM).2
    obtain ⟨hHc, _⟩ := hH0 true c hdc (by
      rcases Nat.lt_or_ge c (r + L) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by omega, rfl⟩)
    simp only [valB, cond_true] at hHc
    rw [hcv] at hHc
    have hy : y ≠ z := by
      intro h; rw [h] at hlt1; exact T.not_lt_z _ hlt1
    have hHy := holeT_arg hy hHc hcb
    have hOy := ohole_of_holeT hHy
    have hlev : holeLev y = μ := holeLev_holeT hHy
    have hseedne : (drop1 M (r + L) rkM).o r ≠ z := by
      intro h0; rw [h0] at hseed1
      exact T.not_lt_z _ (lt_of_lt_of_le (T.z_lt_psi _ _ _) hseed1)
    refine persist_of_tp1 hOy (hseedle m) ?_
    classical
    have hiM : i < M.length := by omega
    have hLd : ∀ d ∈ L', d < M.length := fun d hd => (mem_children (show d ∈ children M i by
      rw [hch]; simp [hd])).2
    rw [preState_eq hC hG.toOT hLd] at hlt1 ⊢
    have hCL : CL M i = L'.filter (fun d => decide (Counted M i d)) ++ c ::
        R.filter (fun d => decide (Counted M i d)) := by
      unfold CL; rw [hch, List.filter_append, List.filter_cons, if_pos (by simpa using hcnt)]
    by_cases hB : spArg (ρ.v i) z (sumN ((L'.filter (fun d => decide (Counted M i d))).map ρ.o)) = z
    · rw [hB]
      exact lt_of_le_of_ne (z_le _) (Ne.symm (fsD_ne_z_oh hOy hseedne))
    · refine lt_fsD_of_kindG hseedne hlt1 hOy (hPH i hiM _ c _ hCL s y hcv hB ⟨hlt1, hlt2⟩) ?_
      intro hlo hc
      refine cutNSG_ltG hseedne hc hlt1 hOy ?_ (hLeafS i _ c _ hi hdi hCL hdc s y hcv hB hlt1 hlt2 hlo hOy)
      intro t' k hp hk htk
      refine lt_of_lt_of_le (om_lt_eta ?_) hseed1
      rw [← hlev, cpairG_holeLev hp hk, ← lt_succ_iff, show succ (init k) = app (init k) one from rfl,
        init_app_one hk]
      exact htk
  have hnest : ∀ m i, BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m) i →
      ∀ j ∈ children M i, col M j = bump M i → ∀ k ∈ children M j,
        ¬ DepXB M (BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m)) true k := fun m =>
    WfQnA17.hnest_of hlen hR0 hZ2 hSD hZ1 hUAT hUAB h1 hx2 hqr hq (fun i h => h.2.1) (hBr m) (hKr m)
  have hrB : ∀ n, 2 ≤ n →
      ¬ DepXB M (BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) (n - 2))) true r := fun n _ =>
    WfQnA17.hrB_of hlen hR0 hZ2 hSD hZ1 hUAT hUAB h1 hx2 hqr hq (fun i h => h.2.1) (hBr (n - 2))
  have hna : ∀ m i, BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m) i →
      WfQnL6.BumpNA M (r + L) ρ (gamS μ br ((drop1 M (r + L) rkM).o r) m) i := by
    intro m i hBi
    obtain ⟨hi, hdi, _, _, h2i, _, _⟩ := id hBi
    have hζfix := gamS_fix hrot hcb hμ (hS vr (lt_irrefl' _) hrot) hbrl hseedfix hseedΩ m
    have hζΩ := gamS_ge_omfix (isOT_arg hrot) hcb hbrl hseedΩ m
    have hok : ∀ t, isOT t = true → HoleT μ br vr t →
        isOT (fsD t (gamS μ br ((drop1 M (r + L) rkM).o r) m)) = true ∧
        fsD t (gamS μ br ((drop1 M (r + L) rkM).o r) m) < t :=
      fun t hot hH => hok_of_holeT hrot hcb hμ hS hot hH m
    have hTPLc := WfQnH3.tplB_of_tpLoSX hTPLX (hin m) (by simpa only [hlast] using h1)
      (by simpa only [hlast] using hqr) (by simpa only [hlast] using hx2) hroμ (by simpa only [hlast] using hox)
      (by simpa only [hlast] using hseedle m)
    simp only [hlast] at hTPLc
    cases m with
    | zero =>
      exact WfQnA14.bump_naB (X := σ) hlen hR0 hZ2 hSD hZ1 hUAT hUAB hx2 hq hC hG hKD hTD
        hrx hA hro hcb hμr hbr hHx hF1 hOS hS2 hS3 hTPLc hbrl hs hσz hζfix hζΩ hok i hi hdi h2i (hnest 0 i hBi)
    | succ m =>
      have hne' : gamS μ br ((drop1 M (r + L) rkM).o r) m ≠ z := by
        intro h
        have := gamS_ge_omfix (isOT_arg hrot) hcb hbrl hseedΩ m
        rw [h] at this
        exact T.not_lt_z _ (lt_of_lt_of_le (T.z_lt_psi _ _ _) this)
      exact WfQnA14.bump_naB (X := fs br (gamS μ br ((drop1 M (r + L) rkM).o r) m)) hlen hR0 hZ2 hSD
        hZ1 hUAT hUAB hx2 hq hC hG hKD hTD hrx hA hro hcb hμr hbr hHx hF1 hOS hS2 hS3
        hTPLc hbrl rfl (fs_ne_z_big hcb hne') hζfix hζΩ hok i hi hdi h2i (hnest (m + 1) i hBi)
  have hSd : SeedOK μ br μ ((drop1 M (r + L) rkM).o r) := by
    have := hS vr (lt_irrefl' vr) hrot; rwa [← hμr] at this
  have hRes := WfQnA15.resT1B_of (vr := vr) hlen hL hd0e hR0 hZ2 hSD hZ1 hUAT hUAB h1 hx2 hq hC hG hroμ hcb hSd hox
    hVlt hnest hRwin hna hRest
  exact WfQnA12.t1_main_dropG2B hlen hL hd0e hR0 hZ2 hSD hZ1 hUAT hUAB hR12 hBE hR01 h00 h1 hx2 hqr hC hG hRM
    hVS hF hFO hKD hTD hdrop hne hcb hμr hbr hro hF1 (B := fun n => BadSet M (r + L) ρ r
      (gamS μ br ((drop1 M (r + L) rkM).o r) (n - 2)))
    (fun n i h => h.2.1) hrB (fun n _ => hVm (n - 2)) (fun n _ => hTPLm (n - 2)) hbrl hW hsM hpM hG1 hRes
    Pn hP1 hPsB

end

/-- **The limit leaves of a cut at the seed, on the frames of `D`** (frame `t = 1`, `q ≠ r`). -/
def TP1LeafS (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop :=
  ∀ r μ b, par M 1 (M.length - 1) = some r → par M 0 (M.length - 1) ≠ some r →
    entry M 2 (M.length - 1) = 0 → ρ.o r = psi μ b z →
    ∀ i (L : List Nat) (c : Nat) (R : List Nat), i < M.length - 1 → DepX M (M.length - 1) true i →
      CL M i = L ++ c :: R → DepX M (M.length - 1) true c → ∀ s y, ρ.o c = psi s y z → stB ρ i L ≠ z →
      lt (stB ρ i L) y = true → lt (psi (ρ.v i) z z) (psi s y z) = true →
      (split y (psi (succ s) z z)).2 = z → OHole y →
      ∀ k, CPairG s (stB ρ i L) y s k → isSucc k = false → OHole k → s < k →
        s < fsD k ((drop1 M (M.length - 1) rk).o r)

/-- The shape form gives the leaves at the seed (the seed is not `0`). -/
theorem tp1LeafS_of_pfx {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (h : TP1LeafPfx M ρ)
    (hseed : ∀ r μ b, par M 1 (M.length - 1) = some r → par M 0 (M.length - 1) ≠ some r →
      entry M 2 (M.length - 1) = 0 → ρ.o r = psi μ b z → (drop1 M (M.length - 1) rk).o r ≠ z) :
    TP1LeafS M ρ rk := by
  intro r μ b h1 h0 h2 hro i L c R hi _ hcl _ s y hcy hB hlt htr hlo hOy k hp hk hOk hsk
  obtain ⟨t, rfl⟩ := h i (by omega) L c R hcl s y hcy hB hlt htr hlo hOy k hp hk hOk hsk
  have ht : t ≠ z := by
    rintro rfl
    rw [app_z_right] at hsk
    exact lt_irrefl' _ hsk
  exact lt_fsD_app ht hOk (hseed r μ b h1 h0 h2 hro)

/-- **The frame facts read by the step `t = 1`, `q ≠ r`**, with the leaves at the seed in place of `TP1`. -/
def QNFrameInputsL (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop :=
  TP1LeafS M ρ rk ∧ TPLoSX M ρ rk ∧ AbsDSX M ρ rk ∧ AbsUS M ρ rk

/-- **`qn_carrierV3` from `QNFrameInputsL`** (`PH3cG` is read from the invariant). -/
theorem qn_carrierV3_of_inputsL {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hQ : QNFrameInputsL M ρ rk)
    {r L d0 : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hd0e : entry M 0 (r + L) = entry M 0 r + d0)
    (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hin : ∀ m, WfQnH3.TPLoSXIn M ρ r (ρ.v r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m))
    (hVlt : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → vOpt ρ (par M 1 i) < ρ.o r)
    (hBr : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → i < r)
    (hKr : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → ∀ j ∈ children M i,
      col M j = bump M i → ∀ k ∈ children M j, DepX M (r + L) true k → r ≤ k)
    (hRwin : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i →
      ∀ q ∈ summands (vOpt ρ (par M 1 i)), ¬ q < fsD (ρ.o r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) → q < ρ.o r →
        Lhd z q (ρ.o r))
    (hRest : WfQnA15.ResT1Bv M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2))))
    (hPsB : WfQnA8.StepT1B PnV3 M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))) :
    ∀ n, 2 ≤ n → ∃ σ rkN, Inv3V3 (TRIO.gexp M r L d0 0 n) σ rkN ∧
      root (TRIO.gexp M r L d0 0 n) σ < root M ρ := by
  have S := C.S
  have I := C.I
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hlast : M.length - 1 = r + L := by omega
  have hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rk) i ∧ PV2 M ρ (drop1 M (r + L) rk) i := by
    have h := (C.drop (show 2 ≤ M.length from by omega)).1
    rwa [hlast] at h
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  have hnr := not_depX_v_r1 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 hx2
  have hnx : ¬ DepX M (r + L) false (r + L) := by
    intro hd
    cases hd with
    | vpar _ hp hm => rw [h1] at hp; cases hp; exact hnr hm
    | vupg _ _ hu _ => have := upg_succ_lt hu; omega
    | vbump _ h2 _ _ _ _ => exact h2 hx2
  have hdep := dep_anc_x S.uat S.z2 S.r12 S.bumpE2 hlen hx2 hA
  have hlt := dep_strict02 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab I.cons I.good I1.cons I1.rank
    hdrop hx2 hq hnx true r hdep (by omega)
  have hLS := hQ.1 r (ρ.v r) br (by rw [hlast]; exact h1) (by rw [hlast]; exact hqr)
    (by rw [hlast]; exact hx2) hro
  rw [hlast] at hLS
  intro n hn
  obtain ⟨σ, rkN, hCN, hRN, hGN, hPN, hot, hltN⟩ :=
    t1_main_vlocSX3L hlen hL hd0e S.r0p S.z2 S.sibDec S.z1c S.uat S.uab
      S.r12 S.bumpE2 S.r01 S.e00 h1 hx2 hqr I.cons I.good I.rank I.vs I.fc I.fo I.ph hLS
      hQ.2.1 hQ.2.2.1 hQ.2.2.2 I.kd I.td hdrop (ne_of_lt hlt) rfl hro I.rootS I.rootP I1.good
      hin hVlt hBr hKr hRwin hRest PnV3 ⟨rk, I1⟩ hPsB n hn
  obtain ⟨rkV3, J⟩ := hPN
  exact ⟨σ, rkV3, J, hltN⟩

#print axioms t1_main_vlocSX3L
#print axioms tp1LeafS_of_pfx
#print axioms qn_carrierV3_of_inputsL

end Ytosk.AFr
