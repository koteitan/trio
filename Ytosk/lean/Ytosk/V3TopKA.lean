import Ytosk.V3TopVF
import Ytosk.V3ACpVKG
import Ytosk.V3ACpFNoKA

namespace Ytosk.ACpV
open T Classical

theorem ka_split {V V' u : T} (hV : isOT V = true) (hV' : isOT V' = true)
    (huV : u ≤ V) (hVV : V < V') : ∀ n,
    (∀ t, size t ≤ n → isOT t = true → ∀ d ∈ comps u t,
      d ∈ comps u V ∨ d ≤ sh V V' t ∨ ∃ d' ∈ comps u (sh V V' t), d ≤ d') ∧
    (∀ a, size a ≤ n → isOT a = true → V ≤ a → ∀ d ∈ comps u a,
      d ∈ comps u V ∨ d ≤ psi (shf V V' a) z z ∨ ∃ d' ∈ comps u (shf V V' a), d ≤ d') := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro t hn _ d hd
      cases t with
      | z => simp [comps] at hd
      | psi => simp [size] at hn
    · intro a hn _ _ d hd
      cases a with
      | z => simp [comps] at hd
      | psi => simp [size] at hn
  | succ n ih =>
    have hsh : ∀ t, size t ≤ n + 1 → isOT t = true → ∀ d ∈ comps u t,
        d ∈ comps u V ∨ d ≤ sh V V' t ∨ ∃ d' ∈ comps u (sh V V' t), d ≤ d' := by
      intro t hn ht d hd
      cases t with
      | z => simp [comps] at hd
      | psi s y c =>
        have hsn : size s ≤ n := by simp [size] at hn; omega
        have hyn : size y ≤ n := by simp [size] at hn; omega
        have hcn : size c ≤ n := by simp [size] at hn; omega
        have hs := isOT_sub ht
        have hy := isOT_arg ht
        have hc := isOT_rest ht
        have hnew := isOT_sh hV hV' hVV ht
        by_cases hVs : V < s
        · have hsu : ¬ s < u := not_lt.mpr (le_trans huV (le_of_lt hVs))
          have hfu : ¬ shf V V' s < u := not_lt.mpr
            (le_trans huV (le_trans (le_of_lt hVV) (le_shf hV hV' (le_of_lt hVV) hs (le_of_lt hVs))))
          rw [sh_psi_gt hVs] at hnew ⊢
          simp only [comps, if_neg (show ¬ lt s u = true from hsu), List.mem_append, List.mem_cons] at hd
          rcases hd with (he | hd | hd) | hd
          · subst d
            exact Or.inr (Or.inr ⟨sh V V' y, comps_psi_mem_of hfu (Or.inl rfl), le_sh hV hV' (le_of_lt hVV) hy⟩)
          · rcases ih.1 y hyn hy d hd with hdV | hle | ⟨d', hd', hle⟩
            · exact Or.inl hdV
            · exact Or.inr (Or.inr ⟨sh V V' y, comps_psi_mem_of hfu (Or.inl rfl), hle⟩)
            · exact Or.inr (Or.inr ⟨d', comps_psi_mem_of hfu (Or.inr (Or.inl hd')), hle⟩)
          · rcases ih.2 s hsn hs (le_of_lt hVs) d hd with hdV | hle | ⟨d', hd', hle⟩
            · exact Or.inl hdV
            · exact Or.inr (Or.inl (le_trans hle (psi_le_psi_anyG (le_refl _))))
            · exact Or.inr (Or.inr ⟨d', comps_psi_mem_of hfu (Or.inr (Or.inr (Or.inl hd'))), hle⟩)
          · rcases ih.1 c hcn hc d hd with hdV | hle | ⟨d', hd', hle⟩
            · exact Or.inl hdV
            · exact Or.inr (Or.inl (le_trans hle (le_of_lt (rest_lt hnew))))
            · exact Or.inr (Or.inr ⟨d', mem_comps_tail hd', hle⟩)
        · rw [sh_psi_le hVs] at hnew ⊢
          simp only [comps, List.mem_append] at hd
          rcases hd with hhead | htail
          · right; right
            refine ⟨d, ?_, le_refl _⟩
            simp only [comps, List.mem_append]
            exact Or.inl hhead
          · rcases ih.1 c hcn hc d htail with hdV | hle | ⟨d', hd', hle⟩
            · exact Or.inl hdV
            · exact Or.inr (Or.inl (le_trans hle (le_of_lt (rest_lt hnew))))
            · exact Or.inr (Or.inr ⟨d', mem_comps_tail hd', hle⟩)
    refine ⟨hsh, ?_⟩
    intro a hn ha hVa d hd
    by_cases hlev : V < lev a
    · rw [shf_eq_sh hV hV' hVV hlev]
      rcases hsh a hn ha d hd with hdV | hle | hcomp
      · exact Or.inl hdV
      · exact Or.inr (Or.inl (le_trans hle (le_of_lt (lt_Om_self _))))
      · exact Or.inr (Or.inr hcomp)
    · have hhead := lev_le_of_le (head_sub_le ha V)
      have hlevsub : lev (sub a V) ≤ lev a := by
        have he : ∀ t : T, lev (head t) = lev t := by intro t; cases t <;> rfl
        simpa only [he] using hhead
      have hfix : sh V V' (sub a V) = sub a V :=
        sh_fix (isOT_sub_sfx ha V) (not_lt.mpr (le_trans hlevsub (le_of_not_gt hlev)))
      have hfa : shf V V' a = add V' (sub a V) := by
        show add V' (sh V V' (sub a V)) = add V' (sub a V)
        rw [hfix]
      obtain ⟨Q, hQ, hQV⟩ := sub_split hV ha hVa
      have hd' : d ∈ comps u Q ∨ d ∈ comps u (sub a V) := by
        have h1 : d ∈ comps u (app Q (sub a V)) := by rw [← hQ]; exact hd
        rw [comps_app] at h1
        exact List.mem_append.mp h1
      rcases hd' with hdQ | hdA
      · obtain ⟨q, hq, hdq⟩ := comps_to_summand hdQ
        exact Or.inl (comps_of_mem_summands (hQV q hq) hdq)
      · right; right
        refine ⟨d, ?_, le_refl _⟩
        rw [hfa]
        obtain ⟨P, hP, _⟩ := add_eq_app_prefix V' (sub a V)
        rw [hP, comps_app]
        exact List.mem_append_right _ hdA

end Ytosk.ACpV

namespace Ytosk
open T Classical

def KVW (V V' a : T) (Lv : List T) (cv u : T) : Prop :=
  ACpF.FDInW V V' a Lv cv ∧ ACpF.KG2 V V' a Lv cv u

theorem qVRAshK_KVW : QVRAshK KVW := by
  intro V V' a Lv cv u hV hV' hVV ha hVa hs hp hlev huV hK hQ
  obtain ⟨hIn, hKG⟩ := hK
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
    obtain ⟨hVFa, hRW⟩ := hIn s y rfl hVs ht1 ht2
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
        · by_cases hgE : g ≤ app (spArg a z (sumN Lv)) (psi s z z)
          · exact Or.inr (Or.inl (Or.inr ⟨huf,
              le_trans hgE (app_le_sh_app hV hV' hVV hBot hOmS)⟩))
          · rcases hRW u huV g (Or.inr hgs) hgE with ⟨d0, hd0, hgd0, hDom⟩ | hRoot
            · rcases hDom with hdd | ⟨d', hd', hdd⟩
              · exact Or.inl (le_trans hgd0 (le_trans hdd hOmA))
              · exact Or.inr (Or.inr ⟨d', hd', le_trans hgd0 hdd⟩)
            · rcases (ACpV.ka_split hV hV' huV hVV (size a)).2 a (le_refl _) ha hVa d hd with
                  hdV | hdd | ⟨d', hd', hdd⟩
              · rcases hRoot d hdV h with hdd | ⟨d', hd', hdd⟩
                · exact Or.inl (le_trans h (le_trans hdd hOmA))
                · exact Or.inr (Or.inr ⟨d', hd', le_trans h hdd⟩)
              · exact Or.inl (le_trans h (le_trans hdd hOmA))
              · exact Or.inr (Or.inr ⟨d', hd', le_trans h hdd⟩)
      · have hgV' : g' ∈ comps u V' :=
          (VDomP.keep_prefix V' (sh V V' (sub t V))).comps hgt
        have hufa : ¬ lt (shf V V' a) u = true :=
          not_lt.mpr (le_trans huV (le_trans hVV' (le_shf hV hV' hVV' ha hVa)))
        rcases hVFa u hufa g' hgV' with h | ⟨d', hd', h⟩
        · exact Or.inl (le_trans h hOmA)
        · exact Or.inr (Or.inr ⟨d', hd', h⟩)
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

theorem t2VRAK_KVW_of {M : Mat} (hIn : T2CopyK ACpF.FDInW M) (hKG : T2VRAK ACpF.KG2 M) :
    T2VRAK KVW M :=
  fun r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV =>
    ⟨hIn r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL,
      hKG r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV⟩

end Ytosk

namespace Ytosk.V3Main
open T Classical WfExQ1 WfT2X WfAbsW G

theorem t2_small_of_framesW {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (h2 : TRIO.srow M (M.length - 1) = 2) (hB : T2BelowAtV3U M ρ)
    (hVS : T2SeedFrames QVSF M) (hFC : T2SeedFrames QFC M)
    (hFD : T2CopyK FDshAt M)
    (hSeed : T2VRASeed M) (hPre : T2VRAPre M ρ) (hCopy : T2VRACopyEsc2 M)
    (hIn : T2CopyK ACpF.FDInW M) (hKG : T2VRAK ACpF.KG2 M) :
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
  have hVRA := vsmallRAll_expand_t2V3U2 qVRAshK_KVW hB C.std C.ne I D hz h2 C.I.vra
    (fun τ hτ => vsmallRAll_congr (hag τ hτ) I1.vra) hSeed hPre hCopy
    (t2VRAK_KVW_of hIn hKG)
  intro n hn σ _ hCN _ hGN _
  exact ⟨hVSN n (by omega) σ hCN hGN, hFCN n (by omega) σ hCN, hVRA n (by omega) σ hCN⟩

end Ytosk.V3Main

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

theorem t2CopyK_FDshAt_of_inWG {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (h2 : TRIO.srow M (M.length - 1) = 2) (hB : T2BelowAtV3U M ρ)
    (hSeedFO : T2SeedFrames QFO M) (hIn : T2CopyK FDInW M) (hKG : T2VRAK ACpF.KG2 M) :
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
    have hK := hKG r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL
      (ρP.v r) (Or.inl haV.symm) (le_refl _)
    rcases hK s y hcv hVs fuel d hd with h | h | ⟨m, d', hd', _⟩
    · exact Or.inl h
    · exact Or.inr h
    · rw [haV, sub_self_T, compsAN_z] at hd'
      simp at hd'
  exact frameDom_sh_rootW hV hV' hVV ha hVa hcOT rfl
    (hFOP i hi Lc c R hCL) hVs htr2 hDom hRoot hKG hFD

theorem hFD_of_inWG (hBXU : T2AtV3 T2BelowAtV3U)
    (hFO : T2AtV3 (fun M _ => T2SeedFrames QFO M))
    (hKG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))
    (hIn : T2AtV3 (fun M _ => T2CopyK FDInW M)) :
    T2AtV3 (fun M _ => T2CopyK FDshAt M) :=
  fun M ρ rk C hz h2 => t2CopyK_FDshAt_of_inWG C hz h2 (hBXU M ρ rk C hz h2) (hFO M ρ rk C hz h2)
    (hIn M ρ rk C hz h2) (hKG M ρ rk C hz h2)

theorem hFD_resWG (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hKG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))
    (hIn : T2AtV3 (fun M _ => T2CopyK FDInW M)) :
    T2AtV3 (fun M _ => T2CopyK FDshAt M) :=
  hFD_of_inWG (chain_hBXU hBXU2) (chain_hFO hK6 hC2R4) hKG hIn

end Ytosk.ACpF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R5_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R4 M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDomR M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R4_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R4 M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDom M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R4_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (h : SeedVFResV3R5_qr_ka M ρ) : SeedVFResV3R4_qr_ka M ρ :=
  ⟨h.pf, fun r L q hlen hr hq hqr hncl hu =>
    t2SeedCDom_ofR hM hS I hlen hr hq hqr (h.cDom r L q hlen hr hq hqr hncl hu), h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R3_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R3 M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDom M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R3_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R4_qr_ka M ρ) : SeedVFResV3R3_qr_ka M ρ :=
  ⟨seedPFResV3R3_of hM hS I Ctx h.pf, h.cDom, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R2_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R2 M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDom M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R2_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (hCan : HCanon)
    (h : SeedVFResV3R3_qr_ka M ρ) : SeedVFResV3R2_qr_ka M ρ :=
  ⟨seedPFResV3R2_of hM hS I Ctx hCan h.pf, h.cDom, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDom M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R2_qr_ka M ρ) :
    SeedVFResV3R_qr_ka M ρ :=
  ⟨seedPFResV3R_of hM hS I Ctx h.pf, h.cDom, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3 M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDom M ρ r L q
  C2 : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → ∀ i, (i = r ∨ i = q) → SeedFr QVF M r L i
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (h : SeedVFResV3R_qr_ka M ρ) (hK : C2Kids M ρ) : SeedVFResV3_qr_ka M ρ :=
  ⟨seedPFResV3_of hM hS I hz h2 h.pf hK, h.cDom, fun r L q k hlen hr hq hqr hcl hu i hi => by
    rcases hi with rfl | rfl
    · exact h.C2r _ L q k hlen hr hq hqr hcl hu
    · exact seedFr_q_C2 hM hS I hz h2 hlen hr hq hqr (hK r L _ k hlen hr hq hqr hcl hu)⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seed_frames_VFV3_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hRes : SeedVFResV3_qr_ka M ρ) : T2SeedFrames QVF M := by
  have hM := Ctx.std
  have hS := Ctx.ne
  have I : Inv3W M ρ rk := coreW Ctx.S Ctx.I
  refine t2_seed_frames_of (Q := QVF) hM hS I ?_ ?_ ?_ ?_
  · intro r L hlen hr hq hXu Lc hLc
    have J := Ctx.pre (r + L) (by have := par_lt M 2 _ r hr; omega) (by omega)
    have h := seed_frames_qr3V3 hM hS I Ctx hz h2 hlen hr hq hXu hLc (hRes.pf.qr r L hlen hr hq hXu Lc hLc)
      J.cons ⟨rk, J.rank⟩
    exact seedFr_and h.1 h.2.2
  · intro r L hlen hr hq hux
    have J := Ctx.pre (r + L) (by have := par_lt M 2 _ r hr; omega) (by omega)
    have hFix := t2SeedSVFix_holdsV3 hM hS I Ctx hlen hr hq hux
    have h := seed_frames_sv3V3 hM hS I Ctx hz h2 hlen hr hq hux (hRes.pf.sv r L hlen hr hq hux) hFix
      J.cons J.rank J.vs J.fo J.fc
    exact seedFr_and h.1 h.2.2
  · intro r L q hlen hr hq hqr Lc hLc i hi
    have J := Ctx.pre (r + L) (by have := par_lt M 2 _ r hr; omega) (by omega)
    have h := seed_frames_qn3V3W hM hS I Ctx hz h2 hlen hr hq hqr hLc (hRes.pf.qn r L q hlen hr hq hqr Lc hLc)
      (t2SeedQNDomV_holds hM hS I hlen hr hq hqr hLc) J.cons ⟨rk, J.rank⟩ i hi
    exact seedFr_and h.1 h.2.2
  · intro r L q hlen hr hq hqr hncl i hi
    cases hu : upg M (r + L - 1) with
    | none =>
      have J := Ctx.pre (r + L) (by have := par_lt M 2 _ r hr; omega) (by omega)
      obtain ⟨hCR, hBig⟩ := hRes.pf.C1 r L q hlen hr hq hqr hncl hu
      have hFix := t2SeedCFix_ofV3 hM hS I Ctx hlen hr hq hqr hncl hCR hBig
      have h := seed_frames_C3V3 hM hS I Ctx hz h2 hlen hr hq hqr hncl hCR hFix
        (hRes.cDom r L q hlen hr hq hqr hncl hu) J.cons J.rank J.vs J.fo J.fc i hi
      exact seedFr_and h.1 h.2.2
    | some k => exact hRes.C2 r L q k hlen hr hq hqr hncl hu i hi
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfT2X WfAbsW G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open Classical G


private theorem hN_of4_qr_ka (hBXU : T2AtV3 T2BelowAtV3U) (hVF : T2AtV3 (fun M ρ => SeedVFResV3_qr_ka M ρ))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M)) (hSeed : T2AtV3 (fun M _ => T2VRASeed M))
    (hPre : T2AtV3 (fun M ρ => T2VRAPre M ρ)) (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M)) (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M)) :
    T2SmallV3 := by
  intro M ρ rk C hz h2
  have hS := seed_frames_VFV3_qr_ka C hz h2 (hVF M ρ rk C hz h2)
  have hVS : T2SeedFrames QVSF M :=
    fun r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl => (hS r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl).1
  have hFC : T2SeedFrames QFC M :=
    fun r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl => (hS r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl).2.2
  exact t2_small_of_framesW C hz h2 (hBXU M ρ rk C hz h2) hVS hFC (hFD M ρ rk C hz h2)
    (hSeed M ρ rk C hz h2) (hPre M ρ rk C hz h2) (hCopy M ρ rk C hz h2) (hVD M ρ rk C hz h2) (hAG M ρ rk C hz h2)
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem hN_of5_qr_ka (hBXU : T2AtV3 T2BelowAtV3U) (hVF : T2AtV3 (fun M ρ => SeedVFResV3_qr_ka M ρ))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hK : T2AtV3 (fun M ρ => ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k →
      T2C2Kids M ρ r L q))
    (hQN : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M)) :
    T2SmallV3 := by
  have hPre : T2AtV3 (fun M ρ => T2VRAPre M ρ) := hPre_of hBXU (fun M ρ rk C hz h2 => (hVF M ρ rk C hz h2).pf) hK
  have hSeed : T2AtV3 (fun M _ => T2VRASeed M) := by
    intro M ρ rk C hz h2
    have I : Inv3W M ρ rk := coreW C.S C.I
    exact t2VRASeed_ofV3N (hBXU M ρ rk C hz h2) C.std C.ne I C hz h2 C.I.vra (hVF M ρ rk C hz h2).pf
      (hPre M ρ rk C hz h2) (hQN M ρ rk C hz h2) (hC M ρ rk C hz h2)
      (fun r L q k hlen hr hq hqr hcl hu =>
        t2C2QKids_of_kids C.std C.ne I hz h2 hlen hr hq hqr (hK M ρ rk C hz h2 r L q k hlen hr hq hqr hcl hu))
  exact hN_of4_qr_ka hBXU hVF hFD hSeed hPre hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem hN_of6_qr_ka (hBXU : T2AtV3 T2BelowAtV3U) (hVF : T2AtV3 (fun M ρ => SeedVFResV3R_qr_ka M ρ))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hK : T2AtV3 (fun M ρ => C2Kids M ρ))
    (hQN : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M)) :
    T2SmallV3 :=
  hN_of5_qr_ka hBXU (fun M ρ rk C hz h2 => seedVFResV3_of_qr_ka C.std C.ne (coreW C.S C.I) hz h2 (hVF M ρ rk C hz h2)
    (hK M ρ rk C hz h2)) hFD hK hQN hC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem hN_of7_qr_ka (hBXU : T2AtV3 T2BelowAtV3U) (hVF : T2AtV3 (fun M ρ => SeedVFResV3R2_qr_ka M ρ))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hK : T2AtV3 (fun M ρ => C2Kids M ρ))
    (hQN : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M)) :
    T2SmallV3 :=
  hN_of6_qr_ka hBXU (fun M ρ rk C hz h2 => seedVFResV3R_of_qr_ka C.std C.ne (coreW C.S C.I) C (hVF M ρ rk C hz h2))
    hFD hK hQN hC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem hN_of8_qr_ka (hCan : HCanon) (hBXU : T2AtV3 T2BelowAtV3U) (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hK : T2AtV3 (fun M ρ => C2Kids M ρ))
    (hQN : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M)) :
    T2SmallV3 :=
  hN_of7_qr_ka hBXU (fun M ρ rk C hz h2 => seedVFResV3R2_of_qr_ka C.std C.ne (coreW C.S C.I) C hCan (hVF M ρ rk C hz h2))
    hFD hK hQN hC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU : T2AtV3 T2BelowAtV3U)
    (hCan : HCanon)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hK : T2AtV3 (fun M ρ => C2Kids M ρ))
    (hC2R : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFO.T2C2RootRel M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU hCan hVF hK hC2R hFD hQNd hSC hCopy hVD hAG


private theorem desc3_res_qr_ka : Desc3 :=
  desc3_of_step_enginesV3UU (hDropV3_of_inputs hDI) hF hAbsU hSeeds hQR hQN hBXU
    (SeedFO.hFO_of_C2rel hC2R)
    (hSF_of4 hCan (fun M ρ rk C hz h2 => (hVF M ρ rk C hz h2).pf) hK hC2R)
    (hSP_of4 hCan (fun M ρ rk C hz h2 => (hVF M ρ rk C hz h2).pf) hK hC2R)
    (hN_of8_qr_ka hCan hBXU hVF hFD hK hQNd hSC hCopy hVD hAG)
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU : T2AtV3 T2BelowAtV3U)
    (hCan : HCanon)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hK3 : T2AtV3 (fun M ρ => C2Kids3 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU hCan hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem desc3_res2_qr_ka : Desc3 :=
  desc3_res_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU hCan hVF
    (fun M ρ rk C hz h2 => c2Kids_of3 C.std C.ne (coreW C.S C.I) hz h2 (hK3 M ρ rk C hz h2))
    (fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu => t2C2RootRel_of3 C.std C.ne (coreW C.S C.I) hz h2
      hlen hr hq hqr hncl (hC2R3 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu))
    hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCan : HCanon)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hK3 : T2AtV3 (fun M ρ => C2Kids3 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCan hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem desc3_res3_qr_ka : Desc3 :=
  desc3_res2_qr_ka hDI hF hAbsU hSeeds hQR hQN (fun M ρ rk C hz h2 => t2BelowAtV3U_of C hz h2 (hBXU2 M ρ rk C hz h2))
    hCan hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCan : HCanon)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hK3 : T2AtV3 (fun M ρ => C2Kids3 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCan hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res3_qr_ka
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  order_pres (desc3_res3_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hCan hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG)
    hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH : HCanonHard)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hK3 : T2AtV3 (fun M ρ => C2Kids3 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res4_qr_ka
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res3_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 (hCanon_of_hard hCanH) hVF hK3 hC2R3 hFD hQNd hSC
    hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH : HCanonHard)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hK4 : T2AtV3 (fun M ρ => C2Kids4 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH hVF hK4 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res5_qr_ka
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res4_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH hVF
    (fun M ρ rk C hz h2 => c2Kids3_of4 C.std C.ne (coreW C.S C.I) hz h2 (hK4 M ρ rk C hz h2))
    hC2R3 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hK4 : T2AtV3 (fun M ρ => C2Kids4 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF hK4 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res6_qr_ka
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res5_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 (hCanonHard_of_2 hCanH2) hVF hK4 hC2R3 hFD hQNd hSC
    hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hK4 : T2AtV3 (fun M ρ => C2Kids4 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF hK4 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res7_qr_ka
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res6_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF hK4
    (fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu => t2C2RootRel3_of4
      (hK4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu) (hC2R4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu))
    hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res8_qr_ka
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res7_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF
    (fun M ρ rk C hz h2 => c2Kids4_of5 C.std C.ne (coreW C.S C.I) hz h2 (hK5 M ρ rk C hz h2))
    hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF4 : T2AtV3 (fun M ρ => SeedVFResV3R4_qr_ka M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF4 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res9_qr_ka
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res8_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R3_of_qr_ka C.std C.ne (coreW C.S C.I) C (hVF4 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF5 : T2AtV3 (fun M ρ => SeedVFResV3R5_qr_ka M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF5 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem translation_order_res10_qr_ka
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res9_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R4_of_qr_ka C.std C.ne (coreW C.S C.I) (hVF5 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hD : HDropV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU : T2AtV3 T2BelowAtV3U)
    (hFO : T2AtV3 (fun M _ => T2SeedFrames QFO M))
    (hSF : T2AtV3 (fun M _ => T2SeedFrames G.QT2F M))
    (hSP : T2AtV3 (fun M _ => T2SeedFrames G.QT2P M))
    (hN : T2SmallV3)

include hD hF hAbsU hSeeds hQR hQN hBXU hFO hSF hSP hN


private theorem inv3V3_step_engines_qr_ka :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_all hD hF (expOutV3_of_core hF (expCore0_of_seedsU hAbsU hSeeds))
    (expOut1_of_step_inputs hF hQR hQN) (expOut2_of_inputsU hF hBXU hFO hSF hSP hN)
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU : T2AtV3 T2BelowAtV3U)
    (hCan : HCanon)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hK : T2AtV3 (fun M ρ => C2Kids M ρ))
    (hC2R : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFO.T2C2RootRel M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU hCan hVF hK hC2R hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res_qr_ka :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_step_engines_qr_ka (hDropV3_of_inputs hDI) hF hAbsU hSeeds hQR hQN hBXU
    (SeedFO.hFO_of_C2rel hC2R)
    (hSF_of4 hCan (fun M ρ rk C hz h2 => (hVF M ρ rk C hz h2).pf) hK hC2R)
    (hSP_of4 hCan (fun M ρ rk C hz h2 => (hVF M ρ rk C hz h2).pf) hK hC2R)
    (hN_of8_qr_ka hCan hBXU hVF hFD hK hQNd hSC hCopy hVD hAG)
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU : T2AtV3 T2BelowAtV3U)
    (hCan : HCanon)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hK3 : T2AtV3 (fun M ρ => C2Kids3 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU hCan hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res2_qr_ka :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU hCan hVF
    (fun M ρ rk C hz h2 => c2Kids_of3 C.std C.ne (coreW C.S C.I) hz h2 (hK3 M ρ rk C hz h2))
    (fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu => t2C2RootRel_of3 C.std C.ne (coreW C.S C.I) hz h2
      hlen hr hq hqr hncl (hC2R3 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu))
    hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCan : HCanon)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hK3 : T2AtV3 (fun M ρ => C2Kids3 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCan hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res3_qr_ka :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res2_qr_ka hDI hF hAbsU hSeeds hQR hQN (fun M ρ rk C hz h2 => t2BelowAtV3U_of C hz h2 (hBXU2 M ρ rk C hz h2))
    hCan hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH : HCanonHard)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hK3 : T2AtV3 (fun M ρ => C2Kids3 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH hVF hK3 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res4_qr_ka :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res3_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 (hCanon_of_hard hCanH) hVF hK3 hC2R3 hFD hQNd hSC
    hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH : HCanonHard)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hK4 : T2AtV3 (fun M ρ => C2Kids4 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH hVF hK4 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res5_qr_ka :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res4_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH hVF
    (fun M ρ rk C hz h2 => c2Kids3_of4 C.std C.ne (coreW C.S C.I) hz h2 (hK4 M ρ rk C hz h2))
    hC2R3 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hK4 : T2AtV3 (fun M ρ => C2Kids4 M ρ))
    (hC2R3 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel3 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF hK4 hC2R3 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res6_qr_ka :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res5_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 (hCanonHard_of_2 hCanH2) hVF hK4 hC2R3 hFD hQNd hSC
    hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hK4 : T2AtV3 (fun M ρ => C2Kids4 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF hK4 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res7_qr_ka :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res6_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF hK4
    (fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu => t2C2RootRel3_of4
      (hK4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu) (hC2R4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu))
    hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R3_qr_ka M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res8_qr_ka :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res7_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF
    (fun M ρ rk C hz h2 => c2Kids4_of5 C.std C.ne (coreW C.S C.I) hz h2 (hK5 M ρ rk C hz h2))
    hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF4 : T2AtV3 (fun M ρ => SeedVFResV3R4_qr_ka M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF4 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res9_qr_ka :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res8_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R3_of_qr_ka C.std C.ne (coreW C.S C.I) C (hVF4 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH2 : HCanonHard2)
    (hVF5 : T2AtV3 (fun M ρ => SeedVFResV3R5_qr_ka M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAG : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2 hVF5 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG


private theorem inv3V3_res10_qr_ka :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res9_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH2
    (fun M ρ rk C hz h2 => seedVFResV3R4_of_qr_ka C.std C.ne (coreW C.S C.I) (hVF5 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R20_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R18 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R20_of_qr_ka (hSib : HSibColV2) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R22 M ρ) : SeedVFResV3R20_qr_ka M ρ :=
  ⟨seedPFResV3R18_of hSib hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R19_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R17 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R19_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R20_qr_ka M ρ) : SeedVFResV3R19_qr_ka M ρ :=
  ⟨seedPFResV3R17_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R18_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R16 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R18_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R19_qr_ka M ρ) : SeedVFResV3R18_qr_ka M ρ :=
  ⟨seedPFResV3R16_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R17_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R15 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R17_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R18_qr_ka M ρ) : SeedVFResV3R17_qr_ka M ρ :=
  ⟨seedPFResV3R15_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R16_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R14 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R16_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R17_qr_ka M ρ) : SeedVFResV3R16_qr_ka M ρ :=
  ⟨seedPFResV3R14_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R15_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R13 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R15_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R16_qr_ka M ρ) : SeedVFResV3R15_qr_ka M ρ :=
  ⟨seedPFResV3R13_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R14_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R12 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R14_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R15_qr_ka M ρ) : SeedVFResV3R14_qr_ka M ρ :=
  ⟨seedPFResV3R12_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R13_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R11 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R13_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (h : SeedVFResV3R14_qr_ka M ρ) : SeedVFResV3R13_qr_ka M ρ :=
  ⟨seedPFResV3R11_of hM hS I h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private structure SeedVFResV3R12_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R10 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R12_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (h : SeedVFResV3R13_qr_ka M ρ) : SeedVFResV3R12_qr_ka M ρ :=
  ⟨seedPFResV3R10_of hM hS I h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R11_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R9 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem seedVFResV3R11_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R12_qr_ka M ρ) : SeedVFResV3R11_qr_ka M ρ :=
  ⟨seedPFResV3R9_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R10_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R8 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R10_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R11_qr_ka M ρ) : SeedVFResV3R10_qr_ka M ρ :=
  ⟨seedPFResV3R8_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R9_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R7 M ρ
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R9_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R10_qr_ka M ρ) : SeedVFResV3R9_qr_ka M ρ :=
  ⟨seedPFResV3R7_of hM hS I Ctx h.pf, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R8_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R7 M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDomR M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R8_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hB : T2BelowAtV3U M ρ)
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hCan : HCanon) (hC : T2VRASeedC M) (h : SeedVFResV3R9_qr_ka M ρ) : SeedVFResV3R8_qr_ka M ρ := by
  refine ⟨h.pf, fun r L q hlen hr hq hqr hncl hun => ?_, h.C2r⟩
  have hC1 := h.pf.C1 r L q hlen hr hq hqr hncl hun
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hcnt := counted_take_last (M := M) (by omega) I.r0p I.z2 I.sd I.z1 I.uat
  have hRk1 : Rk (M.take (M.length - 1)) rk := rk_take (by omega) I.rank hcnt
  rw [show M.length - 1 = r + L by omega] at hRk1
  have hTS : M.take (r + L) ≠ SRO := ne_SRO_of_rk hRk1
  have hTstd : Std (M.take (r + L)) := std_take hM (r + L) (by omega)
  have hBig : T2SeedCBig M ρ r L q := t2SeedCBig_of_canonicalV3 hM hS I Ctx hlen hr hq hqr hncl hun hC1.decP
    (fun τ hτ hG => hCan _ τ rk hTstd hTS hτ hRk1 hG)
  exact t2SeedCDomR_of hB hM hS I Ctx hz h2 hlen hr hq hqr hncl hun hC1 hBig hC
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R7_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R7 M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDomR M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R7_ofN_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (I : Inv3W M ρ rk) (h : SeedVFResV3R8_qr_ka M ρ)
    (hQN : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc) : SeedVFResV3R7_qr_ka M ρ :=
  ⟨h.pf, h.cDom, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private structure SeedVFResV3R6_qr_ka (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R6 M ρ
  cDom : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → T2SeedCDomR M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R6_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R7_qr_ka M ρ) : SeedVFResV3R6_qr_ka M ρ :=
  ⟨seedPFResV3R6_of hM hS I Ctx h.pf, h.cDom, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.V3Main.SeedPF
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R5_of_qr_ka {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R6_qr_ka M ρ) : SeedVFResV3R5_qr_ka M ρ :=
  ⟨seedPFResV3R4_of hM hS I Ctx h.pf, h.cDom, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

-- Bridge from V3TopQNF.lean
namespace Ytosk.AQS
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem seedVFResV3R5_of_R21_qr_ka (hSib : HSibColV2) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (Ctx : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hB : T2BelowAtV3U2 M ρ) (hSC : T2VRASeedC M)
    (hQNd : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc)
    (h : SeedVFResV3R22 M ρ) : SeedVFResV3R5_qr_ka M ρ := by
  have hM := Ctx.std
  have hS := Ctx.ne
  have I : Inv3W M ρ rk := coreW Ctx.S Ctx.I
  have hCanH2 : HCanonHard2 := hCanonHard2_of_3 (hCanonHard3_of_sibCol hSib)
  have h20 := seedVFResV3R20_of_qr_ka hSib hM hS I Ctx h
  have h19 := seedVFResV3R19_of_qr_ka hM hS I Ctx h20
  have h18 := seedVFResV3R18_of_qr_ka hM hS I Ctx h19
  have h17 := seedVFResV3R17_of_qr_ka hM hS I Ctx h18
  have h16 := seedVFResV3R16_of_qr_ka hM hS I Ctx h17
  have h15 := seedVFResV3R15_of_qr_ka hM hS I Ctx h16
  have h14 := seedVFResV3R14_of_qr_ka hM hS I Ctx h15
  have h13 := seedVFResV3R13_of_qr_ka hM hS I h14
  have h12 := seedVFResV3R12_of_qr_ka hM hS I h13
  have h11 := seedVFResV3R11_of_qr_ka hM hS I Ctx h12
  have h10 := seedVFResV3R10_of_qr_ka hM hS I Ctx h11
  have h9 := seedVFResV3R9_of_qr_ka hM hS I Ctx h10
  have h8 := seedVFResV3R8_of_qr_ka (t2BelowAtV3U_of Ctx hz h2 hB) hM hS I Ctx hz h2
    (hCanon_of_hard (hCanonHard_of_2 hCanH2)) hSC h9
  have h7 := seedVFResV3R7_ofN_qr_ka I h8 hQNd
  have h6 := seedVFResV3R6_of_qr_ka hM hS I Ctx h7
  exact seedVFResV3R5_of_qr_ka hM hS I Ctx h6
end
end Ytosk.AQS

namespace Ytosk.AQS
open T Classical V3Main V3Main.SeedPF WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- The repaired lower bundle without any qr or qn domination residual. -/
private theorem seedVFResV3R5_of_Q22_ka (hSib : HSibColV2) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (Ctx : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hB : T2BelowAtV3U2 M ρ) (hSC : T2VRASeedC M)
    (hQNd : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      ∀ Lc, CL M r = Lc ++ [q] → AQN.T2VRAQNDomN M ρ r L q Lc)
    (h : SeedVFResV3R22Q M ρ) : SeedVFResV3R5_qr_ka M ρ := by
  have chain : (∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some r →
      (∀ i, upg M i ≠ some (r + L)) → False) → SeedVFResV3R5_qr_ka M ρ := fun hvac =>
    seedVFResV3R5_of_R21_qr_ka hSib Ctx hz h2 hB hSC hQNd
      ⟨⟨fun r L hlen hr hq hXu _ _ => (hvac r L hlen hr hq hXu).elim, h.C2rP⟩, h.C2r⟩
  refine ⟨seedPFResV3R4_of_C2r hSib Ctx h.C2rP, ?_, h.C2r⟩
  intro r L q hlen hr hq hqr hncl hun
  have vac : ∀ r' L', r' + L' + 1 = M.length → par M 2 (r' + L') = some r' →
      par M 0 (r' + L') = some r' → (∀ i, upg M i ≠ some (r' + L')) → False := by
    intro r' L' hlen' hr' hq' _
    have e : r' + L' = r + L := by omega
    rw [e, hr] at hr'
    rw [e, hq] at hq'
    have er : r = r' := Option.some.inj hr'
    have eq : q = r' := Option.some.inj hq'
    exact hqr (eq.trans er.symm)
  exact (chain vac).cDom r L q hlen hr hq hqr hncl hun

end Ytosk.AQS

-- Bridge from V3TopQNF.lean
namespace Ytosk.ALbB
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical Ytosk Ytosk.LB Ytosk.ALbE Ytosk.WfQrL1 Ytosk.WfQrL10

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 Ytosk.V3Main Ytosk.V3Main.SeedPF
  Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G in
/-- **The base of the sub-class C1** from `BumpC1Star` and the order residuals. -/
private theorem base_c1_qr_ka (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib : HSibColV2)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22Q M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hStar : BumpC1Star) : BumpBase SubC1 := by
  have hG : HGood3 := fun M ρ rk hM hS hne hC hR => by
    obtain ⟨σ, rkS, I⟩ := hInv M hM hS hne
    exact good3_congr I.good (agree_of_cons I.cons hC I.rank)
  intro A hAs hS hE hz ht hcls hsub ρ rkA hC hRA k σ rk hCN hRN r hr2'
  obtain ⟨⟨r1, q1, hr1', hq1', hncl1⟩, hun'⟩ := hsub
  have S := sInv_std hAs hS
  obtain ⟨hX, hJ⟩ := sInvXJ_std hAs hS
  have hpos : 0 < A.length := List.length_pos_of_ne_nil hE
  have hsrow : TRIO.srow A (A.length - 1) = 2 := by rw [← WfCofH1.lastTy_eq]; exact ht
  obtain ⟨q, hq0, hxb0⟩ := hcls
  have hrx : r < A.length - 1 := par_lt A 2 _ r hr2'
  obtain ⟨L, hLd⟩ : ∃ L, L = A.length - 1 - r := ⟨_, rfl⟩
  have hlen : r + L + 1 = A.length := by omega
  have hL : 0 < L := by omega
  have hxe : A.length - 1 = r + L := by omega
  have hr2 : par A 2 (r + L) = some r := by rw [← hxe]; exact hr2'
  have hq : par A 0 (r + L) = some q := by rw [← hxe]; exact hq0
  have hxb : col A (r + L) = bump A q := by rw [← hxe]; exact hxb0
  have hA0 : Anc0 A r (r + L) := anc0_of_par A 2 r _ hr2
  obtain ⟨he2r, h1lt⟩ := par2_facts hX.z2 (show r + L < A.length by omega) hr2
  have hqr : q ≠ r := by
    intro e
    have := e1_of_col (show col A (r + L) = (entry A 0 q + 1, entry A 1 q, 1) from hxb)
    rw [e] at this; omega
  -- the expansion
  set d0 := entry A 0 (r + L) - entry A 0 r with hd0def
  set d1 := entry A 1 (r + L) - entry A 1 r with hd1def
  have hlen2 : 2 ≤ A.length := by omega
  have hzT : ¬ (TRIO.entry A 0 (A.length - 1) = 0 ∧ TRIO.entry A 1 (A.length - 1) = 0 ∧
      TRIO.entry A 2 (A.length - 1) = 0) := fun h => hz ((col_zero_iff A _).mpr h)
  have hexp : ∀ m, expand A m = TRIO.gexp A r L d0 d1 m := by
    intro m
    have h := expand_eq_gexp A m hlen2 hzT (by rw [hsrow, show A.length - 1 = r + L by omega]; exact hr2)
    rw [hsrow, show A.length - 1 = r + L by omega] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  rw [hexp (k + 2)] at hCN hRN
  have hlN : (TRIO.gexp A r L d0 d1 (k + 2)).length = r + (k + 2) * L := TRIO.gexp_length hlen
  have hkL : 2 * L ≤ (k + 2) * L := Nat.mul_le_mul_right L (by omega)
  -- the invariant and `Good3`
  obtain ⟨ρ0, rk0, I0⟩ := hInv A hAs hS hE
  have C0 := ctx3 hDV hF hAs hS hE I0
  have IW : Inv3W A ρ0 rk0 := coreW C0.S C0.I
  have hag0 := agree_of_cons I0.cons hC I0.rank
  have hGA := hG A ρ rkA hAs hS hE hC hRA
  have hGood : ∀ m, 1 ≤ m → ∀ τ, Cons (TRIO.gexp A r L d0 d1 m) τ → Good3 (TRIO.gexp A r L d0 d1 m) τ := by
    intro m hm τ hτ
    obtain ⟨rk', hR'⟩ := rk_expand_t2 hX hJ hz hsrow I0.rank m hm
    rw [hexp m] at hR'
    have hNs : Std (TRIO.gexp A r L d0 d1 m) := by rw [← hexp m]; exact Std.exp _ hAs
    have hNne : TRIO.gexp A r L d0 d1 m ≠ [] := by
      intro h
      have hl : (TRIO.gexp A r L d0 d1 m).length = r + m * L := TRIO.gexp_length hlen
      rw [h] at hl
      have : L ≤ m * L := Nat.le_mul_of_pos_left L (by omega)
      simp at hl; omega
    exact hG _ τ rk' hNs (ne_SRO_of_rk hR') hNne hτ hR'
  have hGN := hGood (k + 2) (by omega) σ hCN
  have hrA : r < A.length := by omega
  have hpq : par A 0 q = some r := par0_q_t2 hAs hS IW hlen hr2 hq hqr
  have hrq : r < q := par_lt A 0 _ _ hpq
  -- the sub-class
  have hr1e : r1 = r := Option.some.inj (hr1'.symm.trans hr2')
  have hq1e : q1 = q := Option.some.inj (hq1'.symm.trans hq0)
  rw [hr1e, hq1e] at hncl1
  have hun : upg A (r + L - 1) = none := by
    rw [← hxe]; exact hun'
  have hqx : q < r + L := par_lt A 0 _ _ hq
  -- the value of `r` in `N`
  have hR5 := AQS.seedVFResV3R5_of_Q22_ka hSib C0 hz hsrow (hBXU2 A ρ0 rk0 C0 hz hsrow)
    (hSC A ρ0 rk0 C0 hz hsrow) (hQNd A ρ0 rk0 C0 hz hsrow) (hVF21 A ρ0 rk0 C0 hz hsrow)
  have hRes : CRel A ρ0 r L q :=
    cRel_of hAs hS IW hlen hr2 hq hqr hun (hR5.pf.C1 r L q hlen hr2 hq hqr hncl1 hun)
  obtain ⟨hC0, hR0, hG0, -⟩ := t2_drop_ctxV3 IW (C0.drop (by omega)) hlen
  have hval := seed_r_value_CV3 hAs hS IW C0 hz hsrow hlen hr2 hq hqr hncl1 hRes hC0 hR0 (k + 2)
    (by omega) (fun m h1 _ τ hτ => hGood m h1 τ hτ) σ hCN (hGN.ot_o q (by rw [hlN]; omega))
    (cl_vals hCN hGN (by rw [hlN]; omega)).2
  rw [show k + 2 - 1 = k + 1 by omega] at hval
  obtain ⟨hXz, hXs, hst⟩ := hStar A ρ0 rk0 C0 hz hsrow r L q hlen hr2 hq hqr hncl1 hun
  have hoA : ρ0.o r = psi (ρ0.v r) (argT A ρ0 r) z := o_cl_eq IW.cons IW.good hrA
  -- `sh^k(X₁) < sh^{k+1}(X₁)`
  have hVot : isOT (ρ0.v r) = true := IW.good.ot_v r hrA
  have hrT : r < (A.take (r + L)).length := by rw [List.length_take]; omega
  have hX1ot : isOT (t2X1 A r L (drop1 A (r + L) rk0)) = true := by
    have h := hG0.ot_o r hrT
    rw [o_cl_eq hC0 hG0 hrT] at h
    exact isOT_arg h
  have hstr := (shIt_lt hVot (qnS_ot IW hrA L q) (qnS_gt A ρ0 r L q) hX1ot
    (c1_strict_holds hAs hS IW C0 hlen hr2 hq hqr hncl1 hun _ hC0) k).2
  have hoA' : ρ.o r = psi (ρ.v r) (argT A ρ0 r) z := by
    rw [← (hag0 r hrA).1, ← (hag0 r hrA).2]; exact hoA
  refine ⟨?_, argT A ρ0 r, hoA', hXz, hXs⟩
  rw [← (hag0 r hrA).1, hoA, hval, fsD_psi hXz hXs]
  exact psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, lt_of_le_of_lt (hst _ hC0 k) hstr⟩)
end
end Ytosk.ALbB

-- Bridge from V3TopQNF.lean
namespace Ytosk.ALbB
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical Ytosk Ytosk.LB Ytosk.ALbE Ytosk.WfQrL1 Ytosk.WfQrL10

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G in
/-- **`HCntRoot2` on the sub-class C of class bump** from the statement `BumpC1Star` about `A` and `A.take x`
(C1), the base of C2, and the order residuals. -/
private theorem hCntRoot2BumpC_of_star_qr_ka (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib : HSibColV2)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22Q M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hStar : BumpC1Star) (hC2 : BumpBase SubC2) : HCntRoot2BumpC := by
  intro A hAs hS hE hz ht hcls hsub
  by_cases hun : upg A (A.length - 1 - 1) = none
  · exact hCntRoot2Bump_of_base hDV hF hBXU2 hInv
      (base_c1_qr_ka hDV hF hBXU2 hSib hVF21 hQNd hSC hInv hStar) A hAs hS hE hz ht hcls ⟨hsub, hun⟩
  · exact hCntRoot2Bump_of_base hDV hF hBXU2 hInv hC2 A hAs hS hE hz ht hcls ⟨hsub, hun⟩
end
end Ytosk.ALbB

-- Bridge from V3TopQNF.lean
namespace Ytosk.ALbB
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


private theorem hCntRoot2Bump_of_leavesA_qr_ka (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib : HSibColV2)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22Q M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hRC : C1RuleCA) (hRB : C1RuleBA) (hC2 : BumpBase SubC2) : HCntRoot2Bump :=
  hCntRoot2Bump_of hDV hF hBXU2
    (hCanon_of_hard (hCanonHard_of_2 (hCanonHard2_of_3 (hCanonHard3_of_sibCol hSib)))) hInv
    (hCntRoot2BumpC_of_star_qr_ka hDV hF hBXU2 hSib hVF21 hQNd hSC hInv
      (bumpC1Star_of_rulesA c1Form_holds hRC hRB) hC2)
end
end Ytosk.ALbB

-- Bridge from V3TopQNF.lean
namespace Ytosk.LbT2Asm
section
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open T Classical Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 WfAbsW WfT2X G


private theorem hCntRoot2_of_leaves_qr_ka (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib : HSibColV2)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22Q M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2) :
    WfCofC3.HCntRoot2 := by
  refine ALbU.hCntRoot2_of_cls
    (ALbB.hCntRoot2Bump_of_leavesA_qr_ka hDV hF hBXU2 hSib hVF21 hQNd hSC hInv hRC hRB hC2)
    (ALbU.hCntRoot2Upg_on (ALbU.hCntRoot2Upg_holds hDV hF hBXU2 hInv)) ?_
  intro A hA hS hE hz ht hcls
  exact ALbC.hCntRoot2Cnt_of hDV hF hBXU2 hInv A hA hS hE hz ht (ALbU.cnt_cls_parts hcls hE)
end
end Ytosk.LbT2Asm

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

private theorem qn_seed_bound_ka : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length →
    par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    ∀ Lc, CL M r = Lc ++ [q] → AQN.T2VRAQNDomN M ρ r L q Lc) :=
  fun M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL =>
    AQN.t2VRAQNDomN_holds C.std C.ne (coreW C.S C.I) hlen hr hq hqr hCL

private theorem hVF5_of_Q22_ka (hSib3 : HSibColV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3R22Q M ρ)) :
    T2AtV3 (fun M ρ => SeedVFResV3R5_qr_ka M ρ) :=
  fun M ρ rk C hz h2 => AQS.seedVFResV3R5_of_Q22_ka (hSibColV2_of_3 hSib3) C hz h2
    (hBXU2 M ρ rk C hz h2) (hSC M ρ rk C hz h2) (qn_seed_bound_ka M ρ rk C hz h2) (hVF M ρ rk C hz h2)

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
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2CopyK ACpF.FDInW M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hFD hSC hCopy hVD hAGP

/-- Order preservation without C2Kids6 and the qr no-switch residual. -/
theorem translation_order_res35ka
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res10_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2
    (hCanonHard2_of_3 (hCanonHard3_of_sibCol (hSibColV2_of_3 hSib3)))
    (hVF5_of_Q22_ka hSib3 hBXU2 hSC hVF21)
    (fun M ρ rk C hz h2 => c2Kids5_of6 C.std C.ne (coreW C.S C.I) hz h2 (AQS.hK6_holds M ρ rk C hz h2))
    hC2R4 hFD qn_seed_bound_ka hSC hCopy hVD
    hAGP hA hB hAS hBE hlt

private theorem inv3V3_noqr_ka : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_res10_qr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2
    (hCanonHard2_of_3 (hCanonHard3_of_sibCol (hSibColV2_of_3 hSib3)))
    (hVF5_of_Q22_ka hSib3 hBXU2 hSC hVF21)
    (fun M ρ rk C hz h2 => c2Kids5_of6 C.std C.ne (coreW C.S C.I) hz h2 (AQS.hK6_holds M ρ rk C hz h2))
    hC2R4 hFD qn_seed_bound_ka hSC hCopy hVD
    hAGP

/-- Surjectivity without C2Kids6 and the qr no-switch residual. -/
theorem translation_surj_res45ka
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t := by
  have hinv := inv3V3_noqr_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hFD hSC hCopy hVD hAGP
  have hC : WfCofC3.HCntRoot2 := LbT2Asm.hCntRoot2_of_leaves_qr_ka
    (hDropV3_of_inputs hDI) hF hBXU2 (hSibColV2_of_3 hSib3) hVF21 qn_seed_bound_ka hSC hinv hRC hRB hC2
  have hG : WfCofH2.HGood3 := by
    intro M ρ rk hM hS hne hC hR
    obtain ⟨σ, rkS, I⟩ := hinv M hM hS hne
    exact good3_congr I.good (agree_of_cons I.cons hC I.rank)
  have hRS : WfCofH3.HRootSP := by
    intro M ρ rk hM hC hR
    by_cases hS : M = SRO
    · subst M
      exact False.elim (not_val_SRO (root SRO ρ) ⟨ρ, rk, hC, hR, rfl⟩)
    · by_cases he : M = []
      · subst M
        simp [roots]
      · obtain ⟨σ, rkS, I⟩ := hinv M hM hS he
        have hagree := agree_of_cons I.cons hC I.rank
        exact ⟨rootS_congr I.rootS hagree, rootP_congr I.rootP hagree⟩
  have hD3 := desc3_of_order (fun hA hB hAS hBE hlt =>
    translation_order_res35ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hFD hSC hCopy hVD hAGP hA hB hAS hBE hlt)
  have hT := hDiagT1_of_RP (rpType_holds hG)
  have hE : WfCofH3.HEngPath := LB.hEngPath_of (hDropV3_of_inputs hDI) hF hQR hinv hD3 hT
  have hBB := LB.hT0BaseB_of (hDropV3_of_inputs hDI) hF hSeeds hinv
  have hBP := LB.hT0BaseP_of (hDropV3_of_inputs hDI) hF hSeeds hinv
  have hG0 := LB.hCntAtG0_of (hDropV3_of_inputs hDI) hF hSeeds hinv hBB hBP
  have hSt := LB.hCntStep0_of (hDropV3_of_inputs hDI) hF hSeeds hinv hBB hBP
  exact WfCofC5.surj_of_C5 hD3 hG hT hE hRS (hDiagLoc_holds hG)
    (hDiagStep_of_BT (hDiagStepBumpTop_of_argNe hG (hDiagBumpArgNe_holds hG)) hG) hG0 hSt
    (hNoSucc1_of_RP (rpType_holds hG)) hC hot hvN hlt

end
end Ytosk.V3Main.SeedPF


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
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hIn hSC hCopy hKG3


private theorem kg2_of_kg3_ka : T2AtV3 (fun M _ => T2VRAK ACpF.KG2 M) := by
  intro M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV
  have hrP : r < (G2 M r L (n - 1)).length := Nat.lt_of_le_of_lt hri hi
  have hVa : ρP.v r ≤ ρP.v i := v_le_of_le1 (vMono1_of hCP hGP) (i + 1) r i (Nat.lt_succ_self i) hg
  have hcP : c < (G2 M r L (n - 1)).length :=
    (mem_children (cl_mem_children (by rw [hCL]; simp))).2
  exact ACpV.kG2_of_kG3 (hGP.ot_v r hrP) (hGP.ot_v i hi) (hGP.ot_o c hcP) hVa
    (hKG3 M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV)

theorem translation_order_res38
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res35ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4
    (hFD_resWG hBXU2 AQS.hK6_holds hC2R4
      (kg2_of_kg3_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hIn hSC hCopy hKG3) hIn)
    hSC hCopy hIn
    (kg2_of_kg3_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hIn hSC hCopy hKG3)
    hA hB hAS hBE hlt

theorem translation_surj_res48
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res45ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4
    (hFD_resWG hBXU2 AQS.hK6_holds hC2R4
      (kg2_of_kg3_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hIn hSC hCopy hKG3) hIn)
    hSC hCopy hIn
    (kg2_of_kg3_ka hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hIn hSC hCopy hKG3)
    hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpV.ka_split
#print axioms Ytosk.qVRAshK_KVW
#print axioms Ytosk.ACpF.hFD_resWG
#print axioms Ytosk.V3Main.SeedPF.translation_order_res38
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res48
