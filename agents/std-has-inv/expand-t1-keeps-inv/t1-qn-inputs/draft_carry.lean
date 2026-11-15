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
theorem qn_chain_o_r {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L d0 : Nat}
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
      ρP.o r = gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 1) ∧ ρP.v r = ρ.v r := by
  have S := C.S
  have I := C.I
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
    rw [gexp_one_eq hlen] at hCP
    have hrT : r < (M.take (r + L)).length := by rw [List.length_take]; omega
    rw [(cons_unique hCP I1.cons I1.rank r hrT).1, (cons_unique hCP I1.cons I1.rank r hrT).2]
    exact ⟨rfl, hv1r⟩
  · obtain ⟨σ, rkN, hCN, hRN, _, hPN, _⟩ :=
      WfQnA18.t1_main_vlocSX3 hlen hL hd0e S.r0p S.z2 S.sibDec S.z1c S.uat S.uab
        S.r12 S.bumpE2 S.r01 S.e00 h1 hx2 hqr I.cons I.good I.rank I.vs I.fc I.fo I.tp1
        I.tplosx I.adsx I.aus I.kd I.td hdrop hne rfl hro I.rootS I.rootP I1.good
        hin hVlt hBr hKr hRwin hRest
        (fun N σ => ∀ k, 1 ≤ k → N = TRIO.gexp M r L d0 0 k →
          σ.o r = gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (k - 1) ∧ σ.v r = ρ.v r) hP1 hPsB n (by omega)
    have hrN : r < (TRIO.gexp M r L d0 0 n).length := by
      rw [hlenN n]
      have : 1 * L ≤ n * L := Nat.mul_le_mul_right L (by omega)
      omega
    rw [(cons_unique hCP hCN hRN r hrN).1, (cons_unique hCP hCN hRN r hrN).2]
    exact hPN n hn1 rfl

/-- **The carried fields at a level without bad calls**: seven of the nine conjuncts of `StepT1Carry`.
Without bad calls the closure is empty, so the valuation of `M[n]` is the glue `glueZ` of the old engine at every
column; the old producers (`ExpStepT1`) apply to the glue with the hole data of `qn_setup` and the chain value of
`qn_chain_o_r`, and the fields pass to `σ` by congruence. -/
theorem carry_clean {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L d0 : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L) (hd0e : entry M 0 (r + L) = entry M 0 r + d0)
    (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hchain : ∀ n, 1 ≤ n → ∀ ρP : Valn, Cons (TRIO.gexp M r L d0 0 n) ρP →
      ρP.o r = gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 1) ∧ ρP.v r = ρ.v r)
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
    FrameClosed (TRIO.gexp M r L d0 0 n) σ ∧ FrameOT (TRIO.gexp M r L d0 0 n) σ ∧
      BumpKidsDec (TRIO.gexp M r L d0 0 n) σ ∧ BumpTermDec (TRIO.gexp M r L d0 0 n) σ ∧
      PH3cG (TRIO.gexp M r L d0 0 n) σ ∧ FC3 (TRIO.gexp M r L d0 0 n) σ ∧
      RootP (TRIO.gexp M r L d0 0 n) σ := by
  have S := C.S
  have I := C.I
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hrx : r < r + L := par_lt M 1 (r + L) r h1
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  obtain ⟨hHD, hox, _, _, _⟩ := qn_setup C hlen h1 hx2 hqr hro
  obtain ⟨rkP, IP⟩ := hPP
  have hlenN : ∀ k, (TRIO.gexp M r L d0 0 k).length = r + k * L := fun k => TRIO.gexp_length hlen
  -- the valuation is the glue
  have hAg : Agree (TRIO.gexp M r L d0 0 n) σ (glueZ M (r + L) ρ (shiftV ρP L)
      (fun _ => gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2))) :=
    fun i hi => ⟨ho i hi (fun h => depXB_none hclean h.2), hv i hi (fun h => depXB_none hclean h.2)⟩
  have hCG := WfQrL8.cons_of_agree hCN hAg
  have hGG := good3_congr hGN hAg
  -- the hypotheses of `ExpStepT1At`
  have hSr := hHD.S (ρ.v r) (lt_irrefl' _) hHD.rot
  have hok : ∀ t, isOT t = true → HoleT (ρ.v r) br (ρ.v r) t →
      isOT (fsD t (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2))) = true ∧
      fsD t (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)) < t :=
    fun t hot hH => hok_of_holeT hHD.rot hHD.cb hHD.hμ hHD.S hot hH (n - 2)
  have hoOT : ∀ i, i < r + L → DepX M (r + L) true i →
      isOT (fsD (ρ.o i) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2))) = true :=
    fun i hi hd => (hok _ (I.good.ot_o i (by omega)) (hHD.hole true i hd hi)).1
  have hvOT : ∀ i, i < r + L → DepX M (r + L) false i →
      isOT (fsD (ρ.v i) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2))) = true :=
    fun i hi hd => (hok _ (I.good.ot_v i (by omega)) (hHD.hole false i hd hi)).1
  have hxN : r + L < (TRIO.gexp M r L d0 0 n).length := by
    rw [hlenN n]
    have : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
    omega
  have hle : ∀ c, c < r + L → DepX M (r + L) true c →
      fsD (ρ.o c) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)) ≤ ρ.o c ∧
      fsD (ρ.o c) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)) ≠ z := by
    intro c hc hd
    refine ⟨le_of_lt (hok _ (I.good.ot_o c (by omega)) (hHD.hole true c hd hc)).2, ?_⟩
    have h := WfQrH5.o_ne_z_of_cons hCG (c := c) (by omega)
    rwa [glueZ_o_dep _ _ _ hc hd] at h
  have hPr : ρP.o r = gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2) := by
    rw [(hchain (n - 1) (by omega) ρP hCP).1, show n - 1 - 1 = n - 2 from by omega]
  have hrP : r < (TRIO.gexp M r L d0 0 (n - 1)).length := by
    rw [hlenN (n - 1)]
    have : 1 * L ≤ (n - 1) * L := Nat.mul_le_mul_right L (by omega)
    omega
  have hlex : ρP.o r ≤ ρ.o (r + L) ∧ ρP.o r ≠ z := by
    refine ⟨?_, WfQrH5.o_ne_z_of_cons hCP hrP⟩
    rw [hPr, hox]
    exact le_of_lt (gamS_lt_om hHD.rot hHD.cb hHD.hμ hSr (n - 2))
  have hH : ∃ μ br' vr seed k0, HoleData M (r + L) ρ μ br' vr seed ∧
      (∀ i : Nat, ∃ k, k0 ≤ k ∧
        (fun _ : Nat => gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)) i = gamS μ br' seed k) ∧
      ρP.o r = gamS μ br' seed k0 ∧ k0 = n - 2 ∧ μ = vr ∧ ρ.o r = psi vr br' z :=
    ⟨ρ.v r, br, ρ.v r, (drop1 M (r + L) rk).o r, n - 2, hHD, fun _ => ⟨n - 2, le_refl _, rfl⟩, hPr, rfl, rfl, hro⟩
  -- the old producers on the glue
  have hfc := expStep_frameClosed_t1S S I.cons I.good I.rank I.fc hlen hL hd0e h1 hx2
    n hn ρP _ hCP hGP IP.fc hCG hGG hoOT hvOT hle hlex hH
  have hfo := expStep_frameOT_t1 hlen hL hd0e S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 hx2 hq I.fo
    n hn ρP _ hCP hGP IP.fo hCG hGG hoOT hvOT hle hlex hH
  have hbd := expStep_bumpDec_t1 hlen hL hd0e S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 hx2 hq
    I.good ⟨I.kd, I.td⟩ n hn ρP _ hCP hGP ⟨IP.kd, IP.td⟩ hCG hGG hoOT hvOT hle hlex hH
  have hrp := expStep_rootP_t1 hlen hL hd0e S.z2 S.uat S.r12 S.bumpE2 S.r01 S.e00 h1 hx2 I.rootP
    n hn ρP _ hCP hGP IP.rootP hCG hGG hoOT hvOT hle hlex hH
  have hph := G.expStep_ph3c_t1S S I.cons I.good I.rank I.ph hlen hL hd0e h1 hx2
    n hn ρP _ hCP hGP IP.ph hCG hGG hoOT hvOT hle hlex hH
  have hf3 := G.expStep_fc3_t1S S I.cons I.good I.rank I.fc3 hlen hL hd0e h1 hx2
    n hn ρP _ hCP hGP IP.fc3 hCG hGG hoOT hvOT hle hlex hH
  -- back to `σ`
  have hAs := hAg.symm
  exact ⟨clField_congr (Q := QFC) hfc hAs, clField_congr (Q := QFO) hfo hAs,
    bumpKidsDec_congr hbd.1 hAs, bumpTermDec_congr hbd.2 hAs,
    G.ph3c_congr hph hAs, G.fc3_congr hf3 hAs, rootP_congr hrp hAs⟩

#print axioms qn_setup
#print axioms carry_clean

#print axioms qn_chain_o_r


end Ytosk.AT1
