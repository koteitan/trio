/-
**copy-level-vp: the level `V′` at the copy columns with `v_P(i) = V` (2026-11-16, agent CpF).**

`qVRAt_sh_high` (V3ACpFHigh) needs `u > V` only for the third alternative of `QVRAt` (a component of `a` at `u`).  When
`a = V` there is no such component (`V` has no component at a level `≥ V`), so the transport also holds from the level
`V` to `f(V) = V′` (`qVRAt_sh_ge`, `qVRAt_sh_root`).  At a guarded column with `v_P(i) = V` this gives `T2VRACopyVp`
(`copyFrame_VRA_root`; `copyFacts_step` is the setup of the copy facts at a step).  `T2VRACopyVp2` is the rest: the
columns with `V < v_P(i)` (`t2VRACopyVp_of_2`, `hVp_of_2`).
-/
import Ytosk.V3ACpFEscLev

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **`QVRAt` moves with `σ` from a level `u ≥ V` to `f(u)`** when `u > V` or `a = V` (then `a` has no component at
`u`). The proof of `qVRAt_sh_high`. -/
theorem qVRAt_sh_ge {V V' a : T} {Lv : List T} {cv u : T} (hV : isOT V = true) (hV' : isOT V' = true)
    (hVV : V < V') (ha : isOT a = true) (hVa : V ≤ a) (hs : ∀ t ∈ Lv ++ [cv], Single t)
    (hp : (Lv ++ [cv]).Pairwise (fun a b => b ≤ a)) (hlev : V < a ∨ ∀ t ∈ Lv ++ [cv], V < lev t)
    (hu : isOT u = true) (hVu : V ≤ u) (hcase : V < u ∨ a = V) (hQ : QVRAt a Lv cv u) :
    QVRAt (shf V V' a) (Lv.map (sh V V')) (sh V V' cv) (shf V V' u) := by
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
  have hyot : isOT y = true := isOT_arg hcvot
  intro s' y' hcv' ht' hhi' hku' g' hg'
  have hua : ¬ a < u := fun h => hku' (shf_lt_shf hV hV' hVV' ha hu hVa h)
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
    have hshOm : sh V V' (psi s z z) = psi (shf V V' s) z z := by rw [sh_psi_gt hVs, sh_z]
    have hsfx := isOT_sub_sfx hsot V
    have hg2 : g' ∈ comps (shf V V' u) (add V' (sh V V' (sub s V))) := hg'
    obtain ⟨P, hP, hPs⟩ := add_eq_app_prefix V' (sh V V' (sub s V))
    rw [hP, comps_app] at hg2
    rcases List.mem_append.mp hg2 with hg | hg
    · exfalso
      obtain ⟨q, hq, hgq⟩ := comps_to_summand hg
      have h0 : g' ∈ comps (shf V V' u) V' := comps_of_mem_summands (hPs q hq) hgq
      rw [comps_nil_of_le hV' (le_shf hV hV' hVV' hu hVu)] at h0
      simp at h0
    · obtain ⟨g, hgs, rfl⟩ := comps_sh hV hV' hVV hu hVu hsfx g' hg
      have hgs' := comps_sub_sub u s V hgs
      have hgot : isOT g = true := isOT_of_mem_comps u hsot hgs'
      rcases hQ' g hgs' with h | h | ⟨d, hd, h⟩
      · left
        have := sh_le_sh hV hV' hVV' hgot (isOT_psi_zz hsot) h
        rwa [hshOm] at this
      · right; left
        rcases h with h | ⟨hne, h⟩
        · exact Or.inl (sh_le_sh hV hV' hVV' hgot hBot h)
        · right
          have huaLt : u < a := lt_of_le_of_ne (not_lt.mp hua) hne
          refine ⟨ne_of_lt (shf_lt_shf hV hV' hVV' hu ha hVu huaLt), ?_⟩
          have hBc : ∀ q ∈ summands (spArg a z (sumN Lv)), psi s y z ≤ q := by
            apply spArg_summands_ge ⟨s, y, rfl⟩ (sumN Lv) z hSot
            · rw [hSsum]
              intro q hq
              exact (List.pairwise_append.mp hp).2.2 q hq _ (by simp)
            · simp [summands]
          have hExt : isOT (app (spArg a z (sumN Lv)) (psi s z z)) = true :=
            isOT_app_of hBot (isOT_psi_zz hsot)
              (fun q hq => le_trans (psi_le_psi_arg (z_le _)) (hBc q hq))
          have hh := sh_le_sh hV hV' hVV' hgot hExt h
          rwa [sh_app, sh_psi_gt hVs, sh_z] at hh
      · rcases hcase with hlt | haV
        swap
        · exfalso
          rw [haV, comps_nil_of_le hV hVu] at hd
          simp at hd
        right; right
        have hd' : d ∈ comps u (add V (sub a V)) := by rwa [add_sub_cancel' hV ha hVa]
        rcases comps_add u V (sub a V) d hd' with h1 | h1
        · rw [comps_nil_of_le hV hVu] at h1; simp at h1
        · have hdot : isOT d = true := isOT_of_mem_comps u (isOT_sub_sfx ha V) h1
          have hfwd := comps_sh_fwd hV hV' hVV hu hlt (size (sub a V)) (sub a V) d (Nat.le_refl _)
            (isOT_sub_sfx ha V) h1
          refine ⟨sh V V' d, ?_, sh_le_sh hV hV' hVV' hgot hdot h⟩
          obtain ⟨P2, hP2, _⟩ := add_eq_app_prefix V' (sh V V' (sub a V))
          show sh V V' d ∈ comps (shf V V' u) (add V' (sh V V' (sub a V)))
          rw [hP2, comps_app]
          exact List.mem_append_right _ hfwd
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

/-- **`QVRAt` at the root value**: from the level `V` of a frame with `a = V` to the level `V′` of its image. -/
theorem qVRAt_sh_root {V V' : T} {Lv : List T} {cv : T} (hV : isOT V = true) (hV' : isOT V' = true)
    (hVV : V < V') (hs : ∀ t ∈ Lv ++ [cv], Single t)
    (hp : (Lv ++ [cv]).Pairwise (fun a b => b ≤ a)) (hlev : V < V ∨ ∀ t ∈ Lv ++ [cv], V < lev t)
    (hQ : QVRAt V Lv cv V) : QVRAt V' (Lv.map (sh V V')) (sh V V' cv) V' := by
  have h := qVRAt_sh_ge hV hV' hVV hV (le_refl V) hs hp hlev hV (le_refl V) (Or.inr rfl) hQ
  rwa [shf_self] at h

/-- **A copy frame of `N` at the level `V′`** from the frame of `P` at the level `V`, at a guarded column with
`v_P(i) = V`. -/
theorem copyFrame_VRA_root {N P : Mat} {σ ρ : Valn} {r L : Nat} {V' : T} {g : Nat → Prop}
    (hF : CopyFacts N P σ ρ r L V' g) (hCP : Cons P ρ) (hGP : Good3 P ρ) (hrP : r < P.length)
    (hV' : isOT V' = true) (hVV : ρ.v r < V')
    {i : Nat} (hri : r ≤ i) (hi : i < P.length) (hgi : g i) (haV : ρ.v i = ρ.v r)
    (hQP : ∀ (Lc : List Nat) (c : Nat) (R : List Nat), CL P i = Lc ++ c :: R →
      QVRAt (ρ.v i) (Lc.map ρ.o) (ρ.o c) (ρ.v r)) :
    ∀ (Lc : List Nat) (c : Nat) (R : List Nat), CL N (i + L) = Lc ++ c :: R →
      QVRAt (σ.v (i + L)) (Lc.map σ.o) (σ.o c) V' := by
  set V := ρ.v r with hVdef
  have hVo : isOT V = true := hGP.ot_v r hrP
  intro Lc c R h
  obtain ⟨hcl, hgc, hngc⟩ := hF i hri hi
  rw [hcl] at h
  obtain ⟨Lc0, rest, hsplit, hLc, hrest⟩ := List.map_eq_append_iff.mp h
  obtain ⟨c0, R0, hrest0, hc, _⟩ := List.map_eq_cons_iff.mp hrest
  rw [hrest0] at hsplit
  have hQ := hQP Lc0 c0 R0 hsplit
  subst hLc; subst hc
  obtain ⟨hsM, hpM⟩ := cl_vals hCP hGP hi
  rw [hsplit] at hsM hpM
  have hmem : ∀ d ∈ Lc0 ++ [c0], d ∈ CL P i := fun d hd => by
    rw [hsplit]
    rcases List.mem_append.mp hd with h | h
    · exact List.mem_append_left _ h
    · simp at h; rw [h]; simp
  have hS' : ∀ t ∈ Lc0.map ρ.o ++ [ρ.o c0], Single t := fun t ht => by
    apply hsM
    rw [List.map_append, List.map_cons]
    rcases List.mem_append.mp ht with h | h
    · exact List.mem_append_left _ h
    · simp at h; rw [h]; simp
  have hP' : (Lc0.map ρ.o ++ [ρ.o c0]).Pairwise (fun a b => b ≤ a) := by
    rw [List.map_append, List.map_cons] at hpM
    have h1 := List.pairwise_append.mp hpM
    refine List.pairwise_append.mpr ⟨h1.1, by simp, fun a ha b hb => ?_⟩
    simp at hb; rw [hb]; exact h1.2.2 a ha _ (by simp)
  rw [List.map_map]
  obtain ⟨hv, hVi, hlt, hd⟩ := hgc hgi
  have hmap : Lc0.map (σ.o ∘ (· + L)) = (Lc0.map ρ.o).map (sh V V') := by
    rw [List.map_map]; apply List.map_congr_left; intro d hd'
    exact (hd d (hmem d (List.mem_append_left _ hd'))).1
  rw [hv, hmap, (hd c0 (hmem c0 (by simp))).1]
  have hlevel : V < ρ.v i ∨ ∀ t ∈ Lc0.map ρ.o ++ [ρ.o c0], V < lev t := by
    rcases Nat.lt_or_ge r i with h1 | h1
    · exact Or.inl (hlt h1)
    · have hir : i = r := by omega
      right
      intro t ht
      have hdl : ∀ d ∈ Lc0 ++ [c0], V < lev (ρ.o d) := by
        intro d hd'
        have hdC := hmem d hd'
        obtain ⟨y', hy'⟩ := o_form hCP hGP (mem_children (cl_mem_children hdC)).2
        rw [hy']; exact (hd d hdC).2 hir
      rcases List.mem_append.mp ht with h | h
      · obtain ⟨d, hd', rfl⟩ := List.mem_map.mp h
        exact hdl d (List.mem_append_left _ hd')
      · simp at h; rw [h]; exact hdl c0 (by simp)
  have h := qVRAt_sh_ge hVo hV' hVV (hGP.ot_v i hi) hVi hS' hP' hlevel hVo (le_refl V) (Or.inr haV) hQ
  rwa [shf_self] at h

/-- **The copy facts at a step of type `t = 2`** (the setup of `vsmallRAll_expand_t2V3U2`), for any valuations of
`M[n]` and `M[n − 1]`. -/
theorem copyFacts_step {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r) {n : Nat} (hn : 2 ≤ n)
    {σ ρP : Valn} (hCN : Cons (G2 M r L n) σ) (hCP : Cons (G2 M r L (n - 1)) ρP)
    (hGP : Good3 (G2 M r L (n - 1)) ρP) :
    CopyFacts (G2 M r L n) (G2 M r L (n - 1)) σ ρP r L (σ.v (r + L)) (TRIO.le1 (G2 M r L (n - 1)) r) ∧
      isOT (σ.v (r + L)) = true ∧ ρP.v r < σ.v (r + L) := by
  have hM := C.std
  have hS := C.ne
  have I : Inv3W M ρ rk := coreW C.S C.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hlen2 : 2 ≤ M.length := by omega
  have hL0 : 0 < L := by omega
  have hx : M.length - 1 = r + L := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have he0lt := anc0_e0_lt hA (by omega)
  obtain ⟨he2r, h1lt⟩ := par2_facts hX.z2 (by omega) hr
  have hgx : TRIO.le1 M r (r + L) := by
    obtain ⟨_, _, _, _, hle, _⟩ := (par2_iff M (show r + L < M.length by omega)).mp hr
    exact hle
  have hd0e : entry M 0 (r + L) = entry M 0 r + (entry M 0 (r + L) - entry M 0 r) := by omega
  have hd0 : 0 < entry M 0 (r + L) - entry M 0 r := by omega
  have hd1 : 0 < entry M 1 (r + L) - entry M 1 r := by omega
  have hexp : ∀ m, expand M m = G2 M r L m := by
    intro m
    have h := expand_eq_gexp M m hlen2 hzT (by rw [h2, hx]; exact hr)
    rw [h2, hx] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  have hRk : ∀ m, 1 ≤ m → ∃ rk, Rk (G2 M r L m) rk := fun m hm => by
    obtain ⟨rk', h'⟩ := rk_expand_t2 hX hJ hz h2 I.rank m hm
    rw [hexp m] at h'; exact ⟨rk', h'⟩
  have hBE : ∀ m, 1 ≤ m → BumpE2 (G2 M r L m) := fun m _ => by
    rw [← hexp m]; exact (sInvX_expand hX m).loc.2.2.1
  have hCR := t2CopyResV3 hM hS I hz h2 r L hlen hr
  have hSD := hX.loc.1
  obtain ⟨rkP, hRP⟩ := hRk (n - 1) (by omega)
  obtain ⟨hKV, hB', hV', hVV⟩ := hCR n hn σ ρP hCN hCP hGP
  have hK := t2GuardKids_gexp hlen hL0 hA hd0e hn hd0 hd1 hgx he2r (hBE (n - 1) (by omega))
  have hRK := t2RootKids_gexp hlen hL0 hA hd0e hn hd0 hd1 hgx he2r hX.r0p hSD
  exact ⟨copy_facts_gexp hlen hL0 hA hd0e hn hd0 hd1 hgx he2r (hBE (n - 1) (by omega))
    hCN hCP hGP hRP hK hKV hRK hB' hV' hVV, hV', hVV⟩

/-- **`T2VRACopyVp` at the columns with `V < v_P(i)`** (at `v_P(i) = V` it is `copyFrame_VRA_root`). -/
def T2VRACopyVp2 (M : Mat) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ∀ n, 2 ≤ n →
    ∀ σ ρP, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    Cons (G2 M r L (n - 1)) ρP → Good3 (G2 M r L (n - 1)) ρP → VSmallRAll (G2 M r L (n - 1)) ρP →
    ∀ i, r ≤ i → i < (G2 M r L (n - 1)).length → TRIO.le1 (G2 M r L (n - 1)) r i → ρP.v r < ρP.v i →
    ∀ (Lc : List Nat) (c : Nat) (R : List Nat), CL (G2 M r L n) (i + L) = Lc ++ c :: R →
    LevAt (G2 M r L n) σ (i + L) (σ.v (r + L)) →
      QVRAt (σ.v (i + L)) (Lc.map σ.o) (σ.o c) (σ.v (r + L))

/-- **`T2VRACopyVp`** at a step of type `t = 2` from `T2VRACopyVp2`. -/
theorem t2VRACopyVp_of_2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (h : T2VRACopyVp2 M) : T2VRACopyVp M := by
  intro r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi hgd Lc c R hCL hu
  obtain ⟨hF, hV', hVV⟩ := copyFacts_step C hz h2 hlen hr hn hCN hCP hGP
  have hrP : r < (G2 M r L (n - 1)).length := Nat.lt_of_le_of_lt hri hi
  have hVa := v_le_of_le1 (vMono1_of hCP hGP) (i + 1) r i (Nat.lt_succ_self i) hgd
  rcases (le_iff _ _).mp hVa with hlt | heq
  · exact h r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi hgd hlt Lc c R hCL hu
  · exact copyFrame_VRA_root hF hCP hGP hrP hV' hVV hri hi hgd heq.symm
      (fun Lc0 c0 R0 h0 => (vsmallRAll_iff.mp hVP) i Lc0 c0 R0 h0 (ρP.v r) (Or.inl heq)) Lc c R hCL

/-- The residual `T2VRACopyVp` of `hE4_of_lev` from `T2VRACopyVp2`. -/
theorem hVp_of_2 (h : T2AtV3 (fun M _ => T2VRACopyVp2 M)) : T2AtV3 (fun M _ => T2VRACopyVp M) :=
  fun M ρ rk C hz h2 => t2VRACopyVp_of_2 C hz h2 (h M ρ rk C hz h2)

#print axioms qVRAt_sh_ge
#print axioms qVRAt_sh_root
#print axioms copyFacts_step
#print axioms t2VRACopyVp_of_2
#print axioms hVp_of_2

end Ytosk.ACpF
