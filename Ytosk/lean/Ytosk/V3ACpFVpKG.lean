/-
**copy-level-vp: `QVRAt` at the level `V′` from `KG2T` at the level `V` (2026-11-16, agent CpF).**

At the level `V′ = f(V)` the components of `f(s) = V′ + σ(s − V)` are exactly the images of the components of `s − V` at
moving positions (under subscripts `> V` only): a subscript `≤ V` is not shifted and is below `V′`
(`comps_sh_backVp`), and a moving component goes to a component at the level `V′` (`compsAN_sh_fwdVp`).  So the three
alternatives of `KG2T V V′ a Lv cv V` (a moving component of `s − V` is at most `Ω_s`, at most the state, or below a
moving component of `a − V`) give the three alternatives of `QVRAt` at `V′` (`qVRAt_sh_Vp`, `copyFrame_VRA_Vp`); no
`QVRAt` of the source frame is used.  `T2VRAK KG2T` supplies `KG2T` at the level `V` when `V` is a level of the source
column.  `T2VRACopyLev3` is `T2VRACopyLev` with this added to its third case; with it `T2VRACopyEsc4` follows from the
levels and `T2VRAK KG2T` (`t2VRACopyEsc4_of_lev3`), and `T2VRACopyVp` is not needed (`inv3V3_resCpF7`).
-/
import Ytosk.V3ACpFInv2

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **A moving component of `t` goes to a component of `σ t` at the level `V′`.** -/
theorem compsAN_sh_fwdVp {V V' : T} (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V') :
    ∀ (n : Nat) {t g : T}, isOT t = true → g ∈ compsAN V V n t →
      sh V V' g ∈ comps V' (sh V V' t)
  | 0, _, _, _, hg => by simp [compsAN] at hg
  | n + 1, z, _, _, hg => by simp [compsAN] at hg
  | n + 1, psi s y c, g, ht, hg => by
    simp only [compsAN, List.mem_append] at hg
    rcases hg with hg | hg
    · by_cases hc : ¬ lt s V = true ∧ lt V s = true
      · rw [if_pos hc] at hg
        rw [sh_psi_gt hc.2]
        have hfu : ¬ shf V V' s < V' := not_lt.mpr
          (le_of_lt (lt_shf hV hV' (le_of_lt hVV) (isOT_sub ht) hc.2))
        simp only [List.mem_cons, List.mem_append] at hg
        rcases hg with rfl | hg | hg
        · exact comps_psi_mem_of hfu (Or.inl rfl)
        · exact comps_psi_mem_of hfu (Or.inr (Or.inl
            (compsAN_sh_fwdVp hV hV' hVV n (isOT_arg ht) hg)))
        · have hd := compsAN_sh_fwdVp hV hV' hVV n
            (isOT_sub_sfx (isOT_sub ht) V) hg
          obtain ⟨P, hP, _⟩ := add_eq_app_prefix V' (sh V V' (sub s V))
          have hidx : sh V V' g ∈ comps V' (shf V V' s) := by
            unfold shf
            rw [hP, comps_app]
            exact List.mem_append.mpr (Or.inr hd)
          exact comps_psi_mem_of hfu (Or.inr (Or.inr (Or.inl hidx)))
      · rw [if_neg hc] at hg
        simp at hg
    · have hd := compsAN_sh_fwdVp hV hV' hVV n (isOT_rest ht) hg
      rw [sh_psi_app, comps_app]
      exact List.mem_append.mpr (Or.inr hd)

/-- **A component of `σ t` at the level `V′` is the image of a moving component of `t`.** -/
theorem comps_sh_backVp {V V' : T} (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V') :
    ∀ (n : Nat) (t g' : T), size t ≤ n → isOT t = true → g' ∈ comps V' (sh V V' t) →
      ∃ g ∈ compsAN V V n t, g' = sh V V' g
  | 0, t, g', hn, ht, hg => by
    cases t with
    | z => simp [sh_z, comps] at hg
    | psi s y c => simp [size] at hn
  | n + 1, t, g', hn, ht, hg => by
    cases t with
    | z => simp [sh_z, comps] at hg
    | psi s y c =>
      have hny : size y ≤ n := by simp [size] at hn; omega
      have hnc : size c ≤ n := by simp [size] at hn; omega
      have hns : size s ≤ n := by simp [size] at hn; omega
      have hsot := isOT_sub ht
      have hyot := isOT_arg ht
      have hcot := isOT_rest ht
      by_cases hVs : V < s
      · have hcond : ¬ lt s V = true ∧ lt V s = true := ⟨not_lt.mpr (le_of_lt hVs), hVs⟩
        rw [sh_psi_gt hVs] at hg
        rcases comps_psi_cases hg with ⟨_, hh⟩ | hc
        · rcases hh with rfl | hh | hh
          · refine ⟨y, ?_, rfl⟩
            simp only [compsAN, if_pos hcond, List.mem_append, List.mem_cons]
            exact Or.inl (Or.inl trivial)
          · obtain ⟨g, hg1, rfl⟩ := comps_sh_backVp hV hV' hVV n y g' hny hyot hh
            refine ⟨g, ?_, rfl⟩
            simp only [compsAN, if_pos hcond, List.mem_append, List.mem_cons]
            exact Or.inl (Or.inr (Or.inl hg1))
          · have hh2 : g' ∈ comps V' (add V' (sh V V' (sub s V))) := hh
            rcases comps_add V' V' (sh V V' (sub s V)) g' hh2 with h1 | h1
            · rw [comps_nil_of_le hV' (le_refl _)] at h1; simp at h1
            · obtain ⟨g, hg1, rfl⟩ := comps_sh_backVp hV hV' hVV n (sub s V) g'
                (le_trans (size_sub_le s V) hns) (isOT_sub_sfx hsot V) h1
              refine ⟨g, ?_, rfl⟩
              simp only [compsAN, if_pos hcond, List.mem_append, List.mem_cons]
              exact Or.inl (Or.inr (Or.inr hg1))
        · obtain ⟨g, hg1, rfl⟩ := comps_sh_backVp hV hV' hVV n c g' hnc hcot hc
          refine ⟨g, ?_, rfl⟩
          simp only [compsAN, List.mem_append]
          exact Or.inr hg1
      · rw [sh_psi_le hVs] at hg
        rcases comps_psi_cases hg with ⟨hfs, _⟩ | hc
        · exact absurd (lt_of_le_of_lt (not_lt.mp hVs) hVV) hfs
        · obtain ⟨g, hg1, rfl⟩ := comps_sh_backVp hV hV' hVV n c g' hnc hcot hc
          refine ⟨g, ?_, rfl⟩
          simp only [compsAN, List.mem_append]
          exact Or.inr hg1

/-- **`QVRAt` at the level `V′`** of the image of a frame, from `KG2T` at the level `V`. -/
theorem qVRAt_sh_Vp {V V' a : T} {Lv : List T} {cv : T} (hV : isOT V = true) (hV' : isOT V' = true)
    (hVV : V < V') (ha : isOT a = true) (hVa : V ≤ a) (hs : ∀ t ∈ Lv ++ [cv], Single t)
    (hp : (Lv ++ [cv]).Pairwise (fun a b => b ≤ a)) (hlev : V < a ∨ ∀ t ∈ Lv ++ [cv], V < lev t)
    (hK : KG2T V V' a Lv cv V) :
    QVRAt (shf V V' a) (Lv.map (sh V V')) (sh V V' cv) V' := by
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
    have hKG := hK s y rfl hVs ht1 ht2
    have hshOm : sh V V' (psi s z z) = psi (shf V V' s) z z := by rw [sh_psi_gt hVs, sh_z]
    have hsfx := isOT_sub_sfx hsot V
    have hg2 : g' ∈ comps V' (add V' (sh V V' (sub s V))) := hg'
    rcases comps_add V' V' (sh V V' (sub s V)) g' hg2 with hg | hg
    · exfalso
      rw [comps_nil_of_le hV' (le_refl _)] at hg
      simp at hg
    · obtain ⟨g, hgA, rfl⟩ := comps_sh_backVp hV hV' hVV (size (sub s V)) (sub s V) g' (Nat.le_refl _) hsfx hg
      have hgs' := comps_sub_sub V s V (compsAN_sub V V _ hgA)
      have hgot : isOT g = true := isOT_of_mem_comps V hsot hgs'
      rcases hKG _ g hgA with h | h | ⟨m, d, hd, h⟩
      · left
        have := sh_le_sh hV hV' hVV' hgot (isOT_psi_zz hsot) h
        rwa [hshOm] at this
      · right; left
        exact Or.inl (sh_le_sh hV hV' hVV' hgot hBot h)
      · right; right
        have hdot : isOT d = true := isOT_of_mem_comps V (isOT_sub_sfx ha V) (compsAN_sub V V m hd)
        have hfwd := compsAN_sh_fwdVp hV hV' hVV m (isOT_sub_sfx ha V) hd
        refine ⟨sh V V' d, ?_, sh_le_sh hV hV' hVV' hgot hdot h⟩
        obtain ⟨P2, hP2, _⟩ := add_eq_app_prefix V' (sh V V' (sub a V))
        show sh V V' d ∈ comps V' (add V' (sh V V' (sub a V)))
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

/-- **A copy frame of `N` at the level `V′`** from `KG2T` at the level `V` of the frame of `P`, at a guarded column. -/
theorem copyFrame_VRA_Vp {N P : Mat} {σ ρ : Valn} {r L : Nat} {V' : T} {g : Nat → Prop}
    (hF : CopyFacts N P σ ρ r L V' g) (hCP : Cons P ρ) (hGP : Good3 P ρ) (hrP : r < P.length)
    (hV' : isOT V' = true) (hVV : ρ.v r < V')
    {i : Nat} (hri : r ≤ i) (hi : i < P.length) (hgi : g i)
    (hQP : ∀ (Lc : List Nat) (c : Nat) (R : List Nat), CL P i = Lc ++ c :: R →
      KG2T (ρ.v r) V' (ρ.v i) (Lc.map ρ.o) (ρ.o c) (ρ.v r)) :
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
  exact qVRAt_sh_Vp hVo hV' hVV (hGP.ot_v i hi) hVi hS' hP' hlevel hQ

/-- **The levels of the copy columns**, with the level `V` of the source column in the third case. -/
def T2VRACopyLev3 (M : Mat) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ∀ n, 2 ≤ n →
    ∀ σ ρP, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    Cons (G2 M r L (n - 1)) ρP → Good3 (G2 M r L (n - 1)) ρP → VSmallRAll (G2 M r L (n - 1)) ρP →
    ∀ i, r ≤ i → i < (G2 M r L (n - 1)).length →
    ∀ (Lc : List Nat) (c : Nat) (R : List Nat), CL (G2 M r L n) (i + L) = Lc ++ c :: R →
    ∀ s y, σ.o c = psi s y z →
    (lt (spArg (σ.v (i + L)) z (sumN (Lc.map σ.o))) y = true ∧ lt (psi (σ.v (i + L)) z z) (psi s y z) = true) →
    (split y (psi (succ s) z z)).1 ≠ z →
    ∀ u, LevAt (G2 M r L n) σ (i + L) u → ¬ lt (σ.v (i + L)) u = true →
      (LevAt (G2 M r L (n - 1)) ρP i u ∧ (TRIO.le1 (G2 M r L (n - 1)) r i → u ≤ ρP.v r)) ∨
      (TRIO.le1 (G2 M r L (n - 1)) r i ∧ ∃ u', LevAt (G2 M r L (n - 1)) ρP i u' ∧ ρP.v r < u' ∧
        u = shf (ρP.v r) (σ.v (r + L)) u') ∨
      (TRIO.le1 (G2 M r L (n - 1)) r i ∧ u = σ.v (r + L) ∧ LevAt (G2 M r L (n - 1)) ρP i (ρP.v r))

theorem t2VRACopyLev_of_3 {M : Mat} (h : T2VRACopyLev3 M) : T2VRACopyLev M :=
  fun r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi Lc c R hCL s y hsy ht hhi u hu hku =>
    (h r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi Lc c R hCL s y hsy ht hhi u hu hku).imp id
      (fun h' => h'.imp id (fun h'' => ⟨h''.1, h''.2.1⟩))

/-- **`T2VRACopyEsc4`** at a step of type `t = 2` from the levels (`T2VRACopyLev3`) and `T2VRAK KG2T`. -/
theorem t2VRACopyEsc4_of_lev3 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hL : T2VRACopyLev3 M) (hKG : T2VRAK KG2T M) : T2VRACopyEsc4 M := by
  intro r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi Lc c R hCL s y hsy ht hhi u hu hku g hg h1 h2' hE h3
  rcases hL r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi Lc c R hCL s y hsy ht hhi u hu hku with
    h | h | ⟨hgd, hueq, hVlev⟩
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    subst hueq
    obtain ⟨hF, hV', hVV⟩ := copyFacts_step C hz h2 hlen hr hn hCN hCP hGP
    have hrP : r < (G2 M r L (n - 1)).length := Nat.lt_of_le_of_lt hri hi
    have hQ := copyFrame_VRA_Vp hF hCP hGP hrP hV' hVV hri hi hgd
      (fun Lc0 c0 R0 h0 => hKG r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hgd Lc0 c0 R0 h0 (ρP.v r) hVlev
        (le_refl _)) Lc c R hCL
    rcases hQ s y hsy ht hhi hku g hg with h | h | h
    · exact lt_irrefl' _ (lt_of_lt_of_le h1 h)
    · rcases h with h | ⟨hne, h⟩
      · exact lt_irrefl' _ (lt_of_lt_of_le h2' h)
      · rcases hE with he | he
        · exact hne he
        · exact lt_irrefl' _ (lt_of_lt_of_le he h)
    · exact h3 h

/-- **`T2VRACopyVp`** (V3ACpFEscLev) at a step of type `t = 2` from the levels and `T2VRAK KG2T`: the level `V′` can
only fall in the third case of `T2VRACopyLev3`. -/
theorem t2VRACopyVp_of_lev3 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hL : T2VRACopyLev3 M) (hKG : T2VRAK KG2T M) : T2VRACopyVp M := by
  intro r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi hgd Lc c R hCL hu s y hsy ht hhi hku g hg
  obtain ⟨hF, hV', hVV⟩ := copyFacts_step C hz h2 hlen hr hn hCN hCP hGP
  have hrP : r < (G2 M r L (n - 1)).length := Nat.lt_of_le_of_lt hri hi
  have hV := hGP.ot_v r hrP
  rcases hL r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi Lc c R hCL s y hsy ht hhi (σ.v (r + L)) hu hku with
    ⟨_, h⟩ | ⟨_, u', hu', hVu', heq⟩ | ⟨_, _, hVlev⟩
  · exact absurd hVV (not_lt.mpr (h hgd))
  · have hlt := lt_shf hV hV' (le_of_lt hVV) (levAt_ot hGP hi hu') hVu'
    rw [← heq] at hlt
    exact absurd hlt (lt_irrefl' _)
  · exact copyFrame_VRA_Vp hF hCP hGP hrP hV' hVV hri hi hgd
      (fun Lc0 c0 R0 h0 => hKG r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hgd Lc0 c0 R0 h0 (ρP.v r) hVlev
        (le_refl _)) Lc c R hCL s y hsy ht hhi hku g hg

/-- The residual `T2VRACopyEsc4` of `hN_res6`, `inv3V3_resCpF4` from the levels and `T2VRAK KG2T`. -/
theorem hE4_of_lev3 (hL : T2AtV3 (fun M _ => T2VRACopyLev3 M)) (hKG : T2AtV3 (fun M _ => T2VRAK KG2T M)) :
    T2AtV3 (fun M _ => T2VRACopyEsc4 M) :=
  fun M ρ rk C hz h2 => t2VRACopyEsc4_of_lev3 C hz h2 (hL M ρ rk C hz h2) (hKG M ρ rk C hz h2)

/-- **Every standard matrix has `Inv3V3`** from the hypotheses `hDI`, `hF`, `hAbsU`, `hSeeds`, `hQR`, `hQN`, `hBXU2`,
`hSib3`, `hVF21`, `hK6`, `hC2R4`, `hQNd` of `translation_order_res30`, the second field of `hAGP` at the rewriting frames
(`KG2T`), and the leaves `FDInLow2`, `T2VRACDomT`, `T2VRASeedCLast2`, `T2VRACopyLev3`. -/
theorem inv3V3_resCpF7 (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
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
    (hLow : T2AtV3 (fun M _ => T2CopyK FDInLow2 M))
    (hLev3 : T2AtV3 (fun M _ => T2VRACopyLev3 M)) :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_resCpF4 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hQNd hDom hLast2 hKG hLow
    (hE4_of_lev3 hLev3 hKG)

#print axioms compsAN_sh_fwdVp
#print axioms comps_sh_backVp
#print axioms qVRAt_sh_Vp
#print axioms t2VRACopyEsc4_of_lev3
#print axioms t2VRACopyVp_of_lev3
#print axioms inv3V3_resCpF7

end Ytosk.ACpF
