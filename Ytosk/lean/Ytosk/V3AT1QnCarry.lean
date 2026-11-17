/-
**t = 1, q ≠ r: the carried fields of the step without bad calls (agent T1, 2026-11-15).**

`V3AT1QnInn.hQN_of_res` reduces `HQNInputsV3` to `HQNResV3`, whose field `carry` (`StepT1Carry`) asks the 8 fields
of `CarryV3` and `RootP` for the true valuation of `M[n]`.  Here `carry` is proved when there is no bad call at the
seed level:

- `qn_setup`: the hole data of the old engine (`HoleData`) from the step context alone (`WfQnH3.hole0`,
  `hcb_of_cof`, `base_seed`, `seedOK_of_lhd_top`).
- `qn_chain_o_r`: every valuation of `M[n]` has `o(r) = ζ_{n-1}`, `v(r) = v_M(r)` and `Good3`.  The engine
  `t1_main_vlocSX3` is run with this statement as the carried property; uniqueness of the valuation transfers it.
- `bad_seed`: a bad call at `ζ_m` is a bad call at the seed.  So without bad calls at the seed the closure is empty
  at every level, and the valuation of `M[n]` is the glue `glueZ` of the old engine at every column (`qn_glue`).
- `qn_chain_fm`: `FrameMapT1` for every valuation of `M[n]` (engine run with `FrameMapT1` as the carried property).
- `carry_clean`: on the glue the old producers apply (`expStep_frameClosed_t1S`, `expStep_frameOT_t1`,
  `expStep_bumpDec_t1`, `expStep_rootP_t1`, `G.expStep_ph3c_t1S`, `G.expStep_fc3_t1S`, `expStep_frameMapT1` with
  `vsmallRAll_of_mapT1`, `expStep_vsmallFS`), and the fields pass to the valuation by congruence.  The residual
  `VSFRes` of `expStep_vsmallFS` is `vsf_frameS` with `PassRootRes`, a theorem at a standard matrix
  (`passRootRes_of_S1`, `s1Std`).  No residual is left.

`hQN_of_res2`: `HQNInputsV3` from `HFrameV3` and `HQNRes2V3`, where `carry` is asked only when a bad call exists at
the seed.
-/
import Ytosk.V3AT1QnInn

namespace Ytosk.AT1
open T Ytosk Ytosk.WfQnE2 Ytosk.WfQnE3 Ytosk.WfBad Ytosk.V3Main Ytosk.WfExQ1 Ytosk.WfExQ2

/-- The closure of an empty set of calls is empty. -/
theorem depXB_none {M : Mat} {B : Nat → Prop} (h : ∀ i, ¬ B i) :
    ∀ {b : Bool} {i : Nat}, ¬ DepXB M B b i := by
  intro b i hd
  induction hd with
  | leaf hB => exact h _ hB
  | ochild _ _ _ _ ih => exact ih
  | ov _ ih => exact ih
  | vpar _ _ _ ih => exact ih
  | vupg _ _ _ _ ih => exact ih
  | vbump _ _ _ _ _ _ ih => exact ih

/-- **The data of the chain at a `t = 1`, `q ≠ r` step** from the step context alone: the hole data of the old
engine (`HoleData`), the value of the leaf, and the base drop of `o(r)`. -/
theorem qn_setup {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z) :
    HoleData M (r + L) ρ (ρ.v r) br (ρ.v r) ((drop1 M (r + L) rk).o r) ∧
      ρ.o (r + L) = psi (succ (ρ.v r)) z z ∧ (drop1 M (r + L) rk).o r ≠ ρ.o r ∧
      (drop1 M (r + L) rk).v r = ρ.v r ∧ br ≠ z := by
  have S := C.S
  have I := C.I
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hrx : r < r + L := par_lt M 1 (r + L) r h1
  have hrM : r < M.length := by omega
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rk) i ∧ PV2 M ρ (drop1 M (r + L) rk) i := by
    have h := (C.drop (show 2 ≤ M.length from by omega)).1
    rwa [show M.length - 1 = r + L from by omega] at h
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
  have hne : (drop1 M (r + L) rk).o r ≠ ρ.o r := ne_of_lt hlt
  have hF1 : ∀ i, r < i → i < r + L → DepX M (r + L) true i → ¬ DepX M (r + L) false i →
      lt (ρ.v r) (ρ.v i) = true :=
    fun i h2 h3 h4 h5 => hF1_t1 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 I.cons I.good I.rank i h2 h3 h4 h5
  have hox : ρ.o (r + L) = psi (succ (ρ.v r)) z z :=
    o_last_t1 hlen I.cons I.good h1 (by have := par1_entry_lt h1; omega) hx2
  have hOS := hOS_t1 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq
  have hpath := hpath_of_par1 h1 hA (by omega)
  have hv1r : (drop1 M (r + L) rk).v r = ρ.v r :=
    base_v_r hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab I.cons I.good I1.cons I1.rank hA (by omega) hqr hpath
  have hotv : ∀ i, i < r + L → isOT ((drop1 M (r + L) rk).v i) = true :=
    fun i hi => (hdrop i hi).2.2
  have hoto : ∀ i, i < r + L → isOT ((drop1 M (r + L) rk).o i) = true :=
    fun i hi => (hdrop i hi).1.2.1
  obtain ⟨σ, hs, hσz, hσge⟩ := seed_arg_ge hlen S.r0p S.z2 S.sibDec S.z1c S.uab h1 hqr I1.cons I1.rank hotv hoto hv1r
  have hsot : isOT (psi (ρ.v r) σ z) = true := by rw [← hs]; exact hoto r hrx
  have hcof0 := t1_cof0 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq I.cons I.good I.kd I.td hox hF1 hOS
  have hcof : ∀ b i, DepX M (r + L) b i → r < i → (i < r + L ∨ (i = r + L ∧ b = true)) →
      cof (valB ρ b i) = .big (ρ.v r) := fun b i hD hri hp => (hcof0 b i hD hri hp).1
  obtain ⟨hcb, hbr⟩ := hcb_of_cof hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab I.cons I.good hOS hcof h1 hx2 hqr
    S.r12 S.bumpE2 hro
  have hrot : isOT (psi (ρ.v r) br z) = true := by rw [← hro]; exact I.good.ot_o r hrM
  have hμ : ¬ lt (ρ.v r) (ρ.v r) = true := lt_irrefl' _
  obtain ⟨hlhd0, _⟩ := base_seed hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab I.cons I.good I1.cons I1.rank hrx
    (hdrop r hrx).1 hv1r hne
  have hlhd : Lhd z (psi (ρ.v r) σ z) (psi (ρ.v r) br z) := by
    rw [← hs]; rw [hro] at hlhd0; exact hlhd0
  have hσb : σ < br := by
    have := hlhd.1; rw [psi_lt_psi_z_iff] at this
    rcases this with h | ⟨_, h⟩
    · exact absurd h (lt_irrefl' _)
    · exact h
  have hS : ∀ a', ¬ lt (ρ.v r) a' = true → isOT (psi a' br z) = true →
      SeedOK a' br (ρ.v r) ((drop1 M (r + L) rk).o r) := by
    intro a' ha' hot'
    rw [hs]
    exact seedOK_of_lhd_top hot' hcb ha' hsot hσb hlhd
  have hS2 := hS2_t1 S.r0p hA (by omega)
  have hS3 := hS3_t1 h1 hA (by omega) hlen S.r0p S.z2 S.sibDec S.z1c
  have hH := WfQnH3.hole0 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq I.cons I.good I.kd I.td hrx hA hro
    hcb rfl hbr hox hF1 hOS hS2 hS3
  exact ⟨⟨hrot, hcb, hμ, hS, ⟨_, _, hs⟩, fun bb i hD hi => (hH bb i hD (Or.inl hi)).1⟩, hox, hne, hv1r, hbr⟩

/-- **The value of `o(r)` along the chain**: every valuation of `M[n]` has `o(r) = ζ_{n-1}`
(`ζ_k = gamS μ br seed k`).  From the engine `t1_main_vlocSX3` run with this statement as the carried property:
`o(r)` is off the closure of the bad calls (`hrB_of`), so it is the glue value `fsD(o(r), ζ_{n-2}) = ζ_{n-1}`. -/
theorem qn_chain_o_r (hF : HFrameV3) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L d0 : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L) (hd0e : entry M 0 (r + L) = entry M 0 r + d0)
    (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hin : ∀ m, WfQnH3.TPLoSXIn M ρ r (ρ.v r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m))
    (hVlt : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → vOpt ρ (par M 1 i) < ρ.o r)
    (hKr : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → ∀ j ∈ children M i,
      col M j = bump M i → ∀ k ∈ children M j, DepX M (r + L) true k → r ≤ k)
    (hRwin : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i →
      ∀ q ∈ summands (vOpt ρ (par M 1 i)), ¬ q < fsD (ρ.o r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) → q < ρ.o r →
        Lhd z q (ρ.o r))
    (hRest : WfQnA15.ResT1Bv M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))) :
    ∀ n, 1 ≤ n → ∀ ρP : Valn, Cons (TRIO.gexp M r L d0 0 n) ρP →
      ρP.o r = gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 1) ∧ ρP.v r = ρ.v r ∧
      Good3 (TRIO.gexp M r L d0 0 n) ρP := by
  have S := C.S
  have I := C.I
  have hQ := hF M ρ rk C.std C.ne C.nonempty C.I C.pre
  have hlast : M.length - 1 = r + L := by omega
  have hLS := hQ.1 r (ρ.v r) br (by rw [hlast]; exact h1) (by rw [hlast]; exact hqr)
    (by rw [hlast]; exact hx2) hro
  rw [hlast] at hLS
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hrx : r < r + L := par_lt M 1 (r + L) r h1
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rk) i ∧ PV2 M ρ (drop1 M (r + L) rk) i := by
    have h := (C.drop (show 2 ≤ M.length from by omega)).1
    rwa [show M.length - 1 = r + L from by omega] at h
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  obtain ⟨hHD, _, hne, hv1r, hbr⟩ := qn_setup C hlen h1 hx2 hqr hro
  have hcb := hHD.cb
  have hnr := not_depX_v_r1 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 hx2
  have hdep := dep_anc_x S.uat S.z2 S.r12 S.bumpE2 hlen hx2 hA
  have hBr : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → i < r :=
    fun _ _ hB => bad_before C hlen h1 hx2 hqr hro hB
  have hlenN : ∀ k, (TRIO.gexp M r L d0 0 k).length = r + k * L := fun k => TRIO.gexp_length hlen
  have hP1 : ∀ k, 1 ≤ k → M.take (r + L) = TRIO.gexp M r L d0 0 k →
      (drop1 M (r + L) rk).o r = gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (k - 1) ∧
      (drop1 M (r + L) rk).v r = ρ.v r := by
    intro k hk he
    have hl := congrArg List.length he
    rw [List.length_take, hlenN k] at hl
    have hk1 : k = 1 := by
      have h2 : k * L = 1 * L := by omega
      exact Nat.eq_of_mul_eq_mul_right hL h2
    subst hk1; exact ⟨rfl, hv1r⟩
  have hPsB : WfQnA8.StepT1B (fun N σ => ∀ k, 1 ≤ k → N = TRIO.gexp M r L d0 0 k →
      σ.o r = gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (k - 1) ∧ σ.v r = ρ.v r) M r L d0 ρ (ρ.v r) br
      ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2))) := by
    intro n hn ρP σ _ _ _ _ _ ho hv k hk he
    have hl := congrArg List.length he
    rw [hlenN n, hlenN k] at hl
    have hkn : n = k := Nat.eq_of_mul_eq_mul_right hL (by omega)
    subst hkn
    have hrN : r < (TRIO.gexp M r L d0 0 n).length := by
      rw [hlenN n]
      have : 1 * L ≤ n * L := Nat.mul_le_mul_right L (by omega)
      omega
    have hnB := WfQnA17.hrB_of hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 hx2 hqr hq
      (B := BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))
      (fun i h => h.2.1) (hBr (n - 2))
    refine ⟨?_, ?_⟩
    · rw [ho r hrN (fun h => hnB h.2), glueZ_o_dep _ _ _ hrx hdep, hro, fsD_here hbr hcb]
      have e : n - 1 = (n - 2) + 1 := by omega
      rw [e]; rfl
    · rw [hv r hrN (fun h => hnr (DepXB.sub (fun _ hj => hj.2.1) h.2)), glueZ_v_lt _ _ _ hrx hnr]
  intro n hn1 ρP hCP
  rcases Nat.eq_or_lt_of_le hn1 with h | h
  · subst h
    rw [gexp_one_eq hlen] at hCP ⊢
    have hrT : r < (M.take (r + L)).length := by rw [List.length_take]; omega
    rw [(cons_unique hCP I1.cons I1.rank r hrT).1, (cons_unique hCP I1.cons I1.rank r hrT).2]
    exact ⟨rfl, hv1r, good3_congr I1.good (agree_of_cons I1.cons hCP I1.rank)⟩
  · obtain ⟨σ, rkN, hCN, hRN, hGσ, hPN, _⟩ :=
      AFr.t1_main_vlocSX3L hlen hL hd0e S.r0p S.z2 S.sibDec S.z1c S.uat S.uab
        S.r12 S.bumpE2 S.r01 S.e00 h1 hx2 hqr I.cons I.good I.rank I.vs I.fc I.fo I.ph hLS
        hQ.2.1 hQ.2.2.1 hQ.2.2.2 I.kd I.td hdrop hne rfl hro I.rootS I.rootP I1.good
        hin hVlt hBr hKr hRwin hRest
        (fun N σ => ∀ k, 1 ≤ k → N = TRIO.gexp M r L d0 0 k →
          σ.o r = gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (k - 1) ∧ σ.v r = ρ.v r) hP1 hPsB n (by omega)
    have hrN : r < (TRIO.gexp M r L d0 0 n).length := by
      rw [hlenN n]
      have : 1 * L ≤ n * L := Nat.mul_le_mul_right L (by omega)
      omega
    rw [(cons_unique hCP hCN hRN r hrN).1, (cons_unique hCP hCN hRN r hrN).2]
    exact ⟨(hPN n hn1 rfl).1, (hPN n hn1 rfl).2, good3_congr hGσ (agree_of_cons hCN hCP hRN)⟩

/-- A bad call at `ζ_m` is a bad call at the seed `ζ_0`: the window `[A[ζ], A)` shrinks when the index grows. -/
theorem bad_seed {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z) {m i : Nat}
    (hB : BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i) :
    BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i := by
  obtain ⟨hHD, _, _, _, hbr⟩ := qn_setup C hlen h1 hx2 hqr hro
  have hSr := hHD.S (ρ.v r) (lt_irrefl' _) hHD.rot
  have hseedle : ∀ m, (drop1 M (r + L) rk).o r ≤ gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m := by
    intro m
    induction m with
    | zero => exact le_refl _
    | succ m ih => exact le_trans ih (gamS_mono hHD.rot hHD.cb hHD.hμ hSr m).le
  obtain ⟨hi, hdi, hbs, h1i, h2i, hW, q, hq, hqW, hqz⟩ := hB
  have hO : OHole (bumpW M ρ i) := by
    rw [hW, hro]
    have hs := not_succ_of_cof_big hHD.cb
    simp [OHole, hbr, hs, hHD.cb]
  exact ⟨hi, hdi, hbs, h1i, h2i, hW, q, hq, hqW,
    fun h => hqz (lt_of_lt_of_le h (fsD_mono_eta hO (hseedle m)))⟩

/-- `FrameMapT1` reads the valuation of `N` only at the columns of `N`. -/
theorem frameMapT1_congr {M : Mat} {ρ : Valn} {r L : Nat} {N : Mat} {σ τ : Valn}
    (h : FrameMapT1 M ρ r L N σ) (hA : Agree N σ τ) : FrameMapT1 M ρ r L N τ := by
  intro k c Lc R s y hcl hsy ht
  have hcN : ∀ d ∈ CL N k, d < N.length := fun d hd => (mem_children (cl_mem_children hd)).2
  have hcm : c ∈ CL N k := by rw [hcl]; simp
  have hc : c < N.length := hcN c hcm
  have hk : k < N.length := by
    have := (mem_children (cl_mem_children hcm)).1; omega
  have hLc : Lc.map τ.o = Lc.map σ.o := List.map_congr_left (fun d hd =>
    ((hA d (hcN d (by rw [hcl]; exact List.mem_append_left _ hd))).1).symm)
  have hvk : τ.v k = σ.v k := ((hA k hk).2).symm
  have hoc : τ.o c = σ.o c := ((hA c hc).1).symm
  rw [hvk, hLc] at ht
  rw [hoc] at hsy
  rcases h k c Lc R s y hcl hsy ht with ⟨Lc', R', yM, h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨Lc', R', yM, h1, by rw [hvk]; exact h2, by rw [hLc]; exact h3, h4, h5, h6⟩
  · exact Or.inr ⟨h1, h2, by rw [hvk]; exact h3, h4⟩

/-- **The glue at a level without bad calls**: the valuation `σ` of `M[n]` agrees with the glue of the old engine at
every column, and the glue satisfies the hypotheses of `ExpStepT1At`. -/
structure GlueData (M : Mat) (r L d0 n : Nat) (ρ ρP σ : Valn) (ζ : T) : Prop where
  ag : Agree (TRIO.gexp M r L d0 0 n) σ (glueZ M (r + L) ρ (shiftV ρP L) (fun _ => ζ))
  cons : Cons (TRIO.gexp M r L d0 0 n) (glueZ M (r + L) ρ (shiftV ρP L) (fun _ => ζ))
  good : Good3 (TRIO.gexp M r L d0 0 n) (glueZ M (r + L) ρ (shiftV ρP L) (fun _ => ζ))
  oOT : ∀ i, i < r + L → DepX M (r + L) true i → isOT (fsD (ρ.o i) ζ) = true
  vOT : ∀ i, i < r + L → DepX M (r + L) false i → isOT (fsD (ρ.v i) ζ) = true
  le : ∀ c, c < r + L → DepX M (r + L) true c → fsD (ρ.o c) ζ ≤ ρ.o c ∧ fsD (ρ.o c) ζ ≠ z
  lex : ρP.o r ≤ ρ.o (r + L) ∧ ρP.o r ≠ z
  hH : ∃ μ br vr seed k0, HoleData M (r + L) ρ μ br vr seed ∧
      (∀ i : Nat, ∃ k, k0 ≤ k ∧ (fun _ : Nat => ζ) i = gamS μ br seed k) ∧
      ρP.o r = gamS μ br seed k0 ∧ k0 = n - 2 ∧ μ = vr ∧ ρ.o r = psi vr br z

theorem qn_glue {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L d0 : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hchain : ∀ n, 1 ≤ n → ∀ ρP : Valn, Cons (TRIO.gexp M r L d0 0 n) ρP →
      ρP.o r = gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 1) ∧ ρP.v r = ρ.v r ∧
      Good3 (TRIO.gexp M r L d0 0 n) ρP)
    {n : Nat} (hn : 2 ≤ n) {ρP σ : Valn}
    (hCP : Cons (TRIO.gexp M r L d0 0 (n - 1)) ρP)
    (hCN : Cons (TRIO.gexp M r L d0 0 n) σ) (hGN : Good3 (TRIO.gexp M r L d0 0 n) σ)
    {B : Nat → Prop} (hclean : ∀ i, ¬ B i)
    (ho : ∀ i, i < (TRIO.gexp M r L d0 0 n).length → ¬ (i < r + L ∧ DepXB M B true i) →
      σ.o i = (glueZ M (r + L) ρ (shiftV ρP L)
        (fun _ => gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2))).o i)
    (hv : ∀ i, i < (TRIO.gexp M r L d0 0 n).length → ¬ (i < r + L ∧ DepXB M B false i) →
      σ.v i = (glueZ M (r + L) ρ (shiftV ρP L)
        (fun _ => gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2))).v i) :
    GlueData M r L d0 n ρ ρP σ (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)) := by
  have I := C.I
  obtain ⟨hHD, hox, _, _, _⟩ := qn_setup C hlen h1 hx2 hqr hro
  have hlenN : ∀ k, (TRIO.gexp M r L d0 0 k).length = r + k * L := fun k => TRIO.gexp_length hlen
  have hAg : Agree (TRIO.gexp M r L d0 0 n) σ (glueZ M (r + L) ρ (shiftV ρP L)
      (fun _ => gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2))) :=
    fun i hi => ⟨ho i hi (fun h => depXB_none hclean h.2), hv i hi (fun h => depXB_none hclean h.2)⟩
  have hCG := WfQrL8.cons_of_agree hCN hAg
  have hSr := hHD.S (ρ.v r) (lt_irrefl' _) hHD.rot
  have hok : ∀ t, isOT t = true → HoleT (ρ.v r) br (ρ.v r) t →
      isOT (fsD t (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2))) = true ∧
      fsD t (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)) < t :=
    fun t hot hH => hok_of_holeT hHD.rot hHD.cb hHD.hμ hHD.S hot hH (n - 2)
  have hxN : r + L < (TRIO.gexp M r L d0 0 n).length := by
    rw [hlenN n]
    have : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
    omega
  have hPr : ρP.o r = gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2) := by
    rw [(hchain (n - 1) (by omega) ρP hCP).1, show n - 1 - 1 = n - 2 from by omega]
  have hrP : r < (TRIO.gexp M r L d0 0 (n - 1)).length := by
    rw [hlenN (n - 1)]
    have : 1 * L ≤ (n - 1) * L := Nat.mul_le_mul_right L (by omega)
    omega
  refine ⟨hAg, hCG, good3_congr hGN hAg,
    fun i hi hd => (hok _ (I.good.ot_o i (by omega)) (hHD.hole true i hd hi)).1,
    fun i hi hd => (hok _ (I.good.ot_v i (by omega)) (hHD.hole false i hd hi)).1, ?_, ?_,
    ⟨ρ.v r, br, ρ.v r, (drop1 M (r + L) rk).o r, n - 2, hHD, fun _ => ⟨n - 2, le_refl _, rfl⟩, hPr, rfl, rfl, hro⟩⟩
  · intro c hc hd
    refine ⟨le_of_lt (hok _ (I.good.ot_o c (by omega)) (hHD.hole true c hd hc)).2, ?_⟩
    have h := WfQrH5.o_ne_z_of_cons hCG (c := c) (by omega)
    rwa [glueZ_o_dep _ _ _ hc hd] at h
  · refine ⟨?_, WfQrH5.o_ne_z_of_cons hCP hrP⟩
    rw [hPr, hox]
    exact le_of_lt (gamS_lt_om hHD.rot hHD.cb hHD.hμ hSr (n - 2))

/-- **The frame map along the chain, without bad calls at the seed**: every valuation of `M[n]` has `FrameMapT1`.
From the engine run with `FrameMapT1` as the carried property; the step is `expStep_frameMapT1` on the glue. -/
theorem qn_chain_fm (hF : HFrameV3) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L d0 : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L) (hd0e : entry M 0 (r + L) = entry M 0 r + d0)
    (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hin : ∀ m, WfQnH3.TPLoSXIn M ρ r (ρ.v r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m))
    (hVlt : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → vOpt ρ (par M 1 i) < ρ.o r)
    (hKr : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → ∀ j ∈ children M i,
      col M j = bump M i → ∀ k ∈ children M j, DepX M (r + L) true k → r ≤ k)
    (hRwin : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i →
      ∀ q ∈ summands (vOpt ρ (par M 1 i)), ¬ q < fsD (ρ.o r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) → q < ρ.o r →
        Lhd z q (ρ.o r))
    (hRest : WfQnA15.ResT1Bv M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2))))
    (hclean : ∀ i, ¬ BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i) :
    ∀ n, 1 ≤ n → ∀ ρP : Valn, Cons (TRIO.gexp M r L d0 0 n) ρP →
      FrameMapT1 M ρ r L (TRIO.gexp M r L d0 0 n) ρP := by
  have S := C.S
  have I := C.I
  have hQ := hF M ρ rk C.std C.ne C.nonempty C.I C.pre
  have hlast : M.length - 1 = r + L := by omega
  have hLS := hQ.1 r (ρ.v r) br (by rw [hlast]; exact h1) (by rw [hlast]; exact hqr)
    (by rw [hlast]; exact hx2) hro
  rw [hlast] at hLS
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hrx : r < r + L := par_lt M 1 (r + L) r h1
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rk) i ∧ PV2 M ρ (drop1 M (r + L) rk) i := by
    have h := (C.drop (show 2 ≤ M.length from by omega)).1
    rwa [show M.length - 1 = r + L from by omega] at h
  obtain ⟨_, _, hne, _, _⟩ := qn_setup C hlen h1 hx2 hqr hro
  have hBr : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → i < r :=
    fun _ _ hB => bad_before C hlen h1 hx2 hqr hro hB
  have hchain := qn_chain_o_r hF C hlen hL hd0e h1 hx2 hqr hro hin hVlt hKr hRwin hRest
  have hlenN : ∀ k, (TRIO.gexp M r L d0 0 k).length = r + k * L := fun k => TRIO.gexp_length hlen
  -- `L ≠ 1`: otherwise the parent of `x` is `r`
  have hL2 : r + 1 ≠ r + L := by
    intro h
    have hL1 : L = 1 := by omega
    subst hL1
    cases hA with
    | step hp hA' =>
      rename_i b
      have h2 := hA'.le
      have h3 := par_lt M 0 _ _ hp
      have hb : b = r := by omega
      subst hb
      exact hqr hp
  have hP1 : FrameMapT1 M ρ r L (M.take (r + L)) (drop1 M (r + L) rk) :=
    (frameMapT1_takeG3 S I.cons I.good I1.cons I1.rank hlen hx2 hdrop
      (fun _ _ hi => absurd hi hL2) (fun hq => absurd hq hqr)).1
  have hPsB : WfQnA8.StepT1B (fun N σ => FrameMapT1 M ρ r L N σ) M r L d0 ρ (ρ.v r) br
      ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2))) := by
    intro n hn ρP σ hCP hGP hPP hCN hGN ho hv
    have hcl : ∀ i, ¬ BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)) i :=
      fun i hB => hclean i (bad_seed C hlen h1 hx2 hqr hro hB)
    have Gd := qn_glue C hlen hL h1 hx2 hqr hro hchain hn hCP hCN hGN hcl ho hv
    exact frameMapT1_congr
      (expStep_frameMapT1 S I.cons I.good I.rank hlen hL hd0e h1 hx2 n hn ρP _ hCP hGP
        ⟨hPP, fun hq => absurd hq hqr⟩ Gd.cons Gd.good Gd.oOT Gd.vOT Gd.le Gd.lex Gd.hH).1 Gd.ag.symm
  intro n hn1 ρP hCP
  rcases Nat.eq_or_lt_of_le hn1 with h | h
  · subst h
    rw [gexp_one_eq hlen] at hCP ⊢
    exact frameMapT1_congr hP1 (agree_of_cons I1.cons hCP I1.rank)
  · obtain ⟨σ, rkN, hCN, hRN, _, hPN, _⟩ :=
      AFr.t1_main_vlocSX3L hlen hL hd0e S.r0p S.z2 S.sibDec S.z1c S.uat S.uab
        S.r12 S.bumpE2 S.r01 S.e00 h1 hx2 hqr I.cons I.good I.rank I.vs I.fc I.fo I.ph hLS
        hQ.2.1 hQ.2.2.1 hQ.2.2.2 I.kd I.td hdrop hne rfl hro I.rootS I.rootP I1.good
        hin hVlt hBr hKr hRwin hRest
        (fun N σ => FrameMapT1 M ρ r L N σ) hP1 hPsB n (by omega)
    exact frameMapT1_congr hPN (agree_of_cons hCN hCP hRN)

/-- **All nine conjuncts of `StepT1Carry` without bad calls at the seed.**  `VSmallF` has no residual: the old
residual `VSFRes` is `vsf_frameS` with `PassRootRes`, which holds at a standard matrix (`passRootRes_of_S1`,
`s1Std`). -/
theorem carry_clean {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L d0 : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L) (hd0e : entry M 0 (r + L) = entry M 0 r + d0)
    (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hchain : ∀ n, 1 ≤ n → ∀ ρP : Valn, Cons (TRIO.gexp M r L d0 0 n) ρP →
      ρP.o r = gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 1) ∧ ρP.v r = ρ.v r ∧
      Good3 (TRIO.gexp M r L d0 0 n) ρP)
    (hfm : ∀ n, 1 ≤ n → ∀ ρP : Valn, Cons (TRIO.gexp M r L d0 0 n) ρP →
      FrameMapT1 M ρ r L (TRIO.gexp M r L d0 0 n) ρP)
    {n : Nat} (hn : 2 ≤ n) {ρP σ : Valn}
    (hCP : Cons (TRIO.gexp M r L d0 0 (n - 1)) ρP) (hGP : Good3 (TRIO.gexp M r L d0 0 (n - 1)) ρP)
    (hPP : PnV3 (TRIO.gexp M r L d0 0 (n - 1)) ρP)
    (hCN : Cons (TRIO.gexp M r L d0 0 n) σ) (hGN : Good3 (TRIO.gexp M r L d0 0 n) σ)
    {B : Nat → Prop} (hclean : ∀ i, ¬ B i)
    (ho : ∀ i, i < (TRIO.gexp M r L d0 0 n).length → ¬ (i < r + L ∧ DepXB M B true i) →
      σ.o i = (glueZ M (r + L) ρ (shiftV ρP L)
        (fun _ => gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2))).o i)
    (hv : ∀ i, i < (TRIO.gexp M r L d0 0 n).length → ¬ (i < r + L ∧ DepXB M B false i) →
      σ.v i = (glueZ M (r + L) ρ (shiftV ρP L)
        (fun _ => gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2))).v i) :
    CarryV3 (TRIO.gexp M r L d0 0 n) σ ∧ RootP (TRIO.gexp M r L d0 0 n) σ := by
  have S := C.S
  have I := C.I
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  obtain ⟨q, hq⟩ := par0_of_anc hA (by have := par_lt M 1 (r + L) r h1; omega)
  obtain ⟨rkP, IP⟩ := hPP
  have Gd := qn_glue C hlen hL h1 hx2 hqr hro hchain hn hCP hCN hGN hclean ho hv
  have hAs := Gd.ag.symm
  -- the old producers on the glue
  have hfc := expStep_frameClosed_t1S S I.cons I.good I.rank I.fc hlen hL hd0e h1 hx2
    n hn ρP _ hCP hGP IP.fc Gd.cons Gd.good Gd.oOT Gd.vOT Gd.le Gd.lex Gd.hH
  have hfo := expStep_frameOT_t1 hlen hL hd0e S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 hx2 hq I.fo
    n hn ρP _ hCP hGP IP.fo Gd.cons Gd.good Gd.oOT Gd.vOT Gd.le Gd.lex Gd.hH
  have hbd := expStep_bumpDec_t1 hlen hL hd0e S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 hx2 hq
    I.good ⟨I.kd, I.td⟩ n hn ρP _ hCP hGP ⟨IP.kd, IP.td⟩ Gd.cons Gd.good Gd.oOT Gd.vOT Gd.le Gd.lex Gd.hH
  have hrp := expStep_rootP_t1 hlen hL hd0e S.z2 S.uat S.r12 S.bumpE2 S.r01 S.e00 h1 hx2 I.rootP
    n hn ρP _ hCP hGP IP.rootP Gd.cons Gd.good Gd.oOT Gd.vOT Gd.le Gd.lex Gd.hH
  have hph := Ytosk.G.expStep_ph3c_t1S S I.cons I.good I.rank I.ph hlen hL hd0e h1 hx2
    n hn ρP _ hCP hGP IP.ph Gd.cons Gd.good Gd.oOT Gd.vOT Gd.le Gd.lex Gd.hH
  have hf3 := Ytosk.G.expStep_fc3_t1S S I.cons I.good I.rank I.fc3 hlen hL hd0e h1 hx2
    n hn ρP _ hCP hGP IP.fc3 Gd.cons Gd.good Gd.oOT Gd.vOT Gd.le Gd.lex Gd.hH
  have hfmN := (expStep_frameMapT1 S I.cons I.good I.rank hlen hL hd0e h1 hx2 n hn ρP _ hCP hGP
    ⟨hfm (n - 1) (by omega) ρP hCP, fun hq => absurd hq hqr⟩ Gd.cons Gd.good Gd.oOT Gd.vOT Gd.le Gd.lex Gd.hH).1
  have hvra := vsmallRAll_of_mapT1 hfmN I.vra
  have hPR : PassRootRes M r L ρ :=
    passRootRes_of_S1 (sInvXJ_std C.std C.ne).1 (s1Std M C.std C.ne) hlen h1 hx2
  have hRes : VSFRes M r L d0 ρ := fun n hn ρP Z hH hCN i hi Lc c R hCL hcd hcx =>
    vsf_frameS S I.cons I.rank ⟨I.good, I.vs, I.fc, I.fo, I.kd, I.td⟩ hlen hL hd0e h1 hx2 hn hH hCN
      (hchain n (by omega) _ hCN).2.2 hi hCL hcd hcx hPR
  have hVr : VrLe r ρ (TRIO.gexp M r L d0 0 (n - 1)) ρP := by
    show ρP.v r ≤ ρ.v r
    rw [(hchain (n - 1) (by omega) ρP hCP).2.1]
  have hvs := (expStep_vsmallFS S I.cons I.good I.rank I.vs hlen hL hd0e h1 hx2 hRes
    n hn ρP _ hCP hGP ⟨hVr, IP.vs⟩ Gd.cons Gd.good Gd.oOT Gd.vOT Gd.le Gd.lex Gd.hH).2
  -- back to `σ`
  exact ⟨⟨vsmallF_of_clField hCN hGN (clField_congr (Q := QVSF) (clField_of_vsmallF Gd.cons Gd.good hvs) hAs),
    clField_congr (Q := QFC) hfc hAs, clField_congr (Q := QFO) hfo hAs,
    bumpKidsDec_congr hbd.1 hAs, bumpTermDec_congr hbd.2 hAs,
    Ytosk.G.ph3c_congr hph hAs, Ytosk.G.fc3_congr hf3 hAs, vsmallRAll_congr hAs hvra⟩, rootP_congr hrp hAs⟩

/-- `QnResV3` with the carried part asked only when there is a bad call at the seed. -/
structure QnRes2V3 (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) (r L d0 : Nat) (br : T) : Prop where
  wit : ∀ m, QnWit M ρ r (ρ.v r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m)
  vlt : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → vOpt ρ (par M 1 i) < ρ.o r
  kids : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → ∀ j ∈ children M i,
      col M j = bump M i → ∀ k ∈ children M j, DepX M (r + L) true k → r ≤ k
  window : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i →
      ∀ q ∈ summands (vOpt ρ (par M 1 i)), ¬ q < fsD (ρ.o r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) → q < ρ.o r →
        Lhd z q (ρ.o r)
  rest : WfQnA15.ResT1Bv M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))
  carry : (∃ i, BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i) →
    StepT1Carry M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))

/-- The narrowed residual at every actual `t = 1`, `q ≠ r` frame. -/
def HQNRes2V3 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → ∀ r L, r + L + 1 = M.length → 0 < L →
    par M 1 (r + L) = some r → entry M 2 (r + L) = 0 → par M 0 (r + L) ≠ some r →
      ∀ br, ρ.o r = psi (ρ.v r) br z →
        QnRes2V3 M ρ rk r L (entry M 0 (r + L) - entry M 0 r) br

/-- **`HQNResV3` from `HQNRes2V3`.** -/
theorem hQNRes_of_res2 (hF : HFrameV3) (h : HQNRes2V3) : HQNResV3 := by
  intro M ρ rk C r L hlen hL h1 hx2 hqr br hro
  have F := h M ρ rk C r L hlen hL h1 hx2 hqr br hro
  refine ⟨F.wit, F.vlt, F.kids, F.window, F.rest, ?_⟩
  by_cases hc : ∃ i, BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i
  · exact F.carry hc
  · have hclean : ∀ i, ¬ BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i := fun i hi => hc ⟨i, hi⟩
    have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
    obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
    have hd0e : entry M 0 (r + L) = entry M 0 r + (entry M 0 (r + L) - entry M 0 r) := by
      have := anc0_e0_lt hA (by omega); omega
    have hBr : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → i < r :=
      fun _ _ hB => bad_before C hlen h1 hx2 hqr hro hB
    have hin := fun m => tpLoSXIn_of_wit C.S hlen hx2 hq h1 (F.wit m) (hBr m) (F.kids m)
    have hchain := qn_chain_o_r hF C hlen hL hd0e h1 hx2 hqr hro hin F.vlt F.kids F.window F.rest
    have hfm := qn_chain_fm hF C hlen hL hd0e h1 hx2 hqr hro hin F.vlt F.kids F.window F.rest hclean
    intro n hn ρP σ hCP hGP hPP hCN hGN ho hv
    exact carry_clean C hlen hL hd0e h1 hx2 hqr hro hchain hfm hn hCP hGP hPP hCN hGN
      (fun i hB => hclean i (bad_seed C hlen h1 hx2 hqr hro hB)) ho hv

/-- **`HQNInputsV3` from the frame lemma and `HQNRes2V3`.** -/
theorem hQN_of_res2 (hF : HFrameV3) (h : HQNRes2V3) : HQNInputsV3 :=
  hQN_of_res hF (hQNRes_of_res2 hF h)

#print axioms qn_setup
#print axioms hQNRes_of_res2
#print axioms hQN_of_res2
#print axioms bad_seed
#print axioms qn_glue
#print axioms qn_chain_fm
#print axioms carry_clean

#print axioms qn_chain_o_r


end Ytosk.AT1
