/-
**esc-with-vra: `QVRAt` moves with `σ` from a level above `V` to its image (2026-11-16, agent CpF).**

`QVRAshK` (V3T2VRA) transports `QVRAt` at a level `u ≤ V` and needs a frame condition `K` (the components of `V′` enter
`f(s)`).  At a level `u > V` no condition is needed (`qVRAt_sh_high`):
- the components of `f(s) = V′ + σ(s − V)` at the level `f(u) ≥ V′` are images under `σ` of components of `s − V` at `u`
  (`comps_sh`, V3Subst; `V′` has no component at a level `≥ V′`);
- conversely a component of `t` at `u` goes to a component of `σ t` at `f(u)` (`comps_sh_fwd`), and the components of `a`
  at `u > V` are components of `a − V` (`V` has no component at a level `≥ V`).
So the three alternatives of `QVRAt a Lv cv u` go to the three alternatives at `f(u)`.
-/
import Ytosk.V3ACpFCopyT

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **A component of `t` at a level `u > V` goes to a component of `σ t` at the level `f(u)`.** -/
theorem comps_sh_fwd {V V' u : T} (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V')
    (hu : isOT u = true) (hVu : V < u) :
    ∀ (n : Nat) (t d : T), size t ≤ n → isOT t = true → d ∈ comps u t →
      sh V V' d ∈ comps (shf V V' u) (sh V V' t)
  | 0, t, d, hn, ht, hd => by
    cases t with
    | z => simp [comps] at hd
    | psi s y c => simp [size] at hn
  | n + 1, t, d, hn, ht, hd => by
    cases t with
    | z => simp [comps] at hd
    | psi s y c =>
      have hny : size y ≤ n := by simp [size] at hn; omega
      have hnc : size c ≤ n := by simp [size] at hn; omega
      have hns : size s ≤ n := by simp [size] at hn; omega
      have hsot := isOT_sub ht
      have hyot := isOT_arg ht
      have hcot := isOT_rest ht
      rcases comps_psi_cases hd with ⟨hsu, hh⟩ | hc
      · have hsu' : u ≤ s := not_lt.mp hsu
        have hVs : V < s := lt_of_lt_of_le hVu hsu'
        rw [sh_psi_gt hVs]
        have hfs : ¬ shf V V' s < shf V V' u := by
          rcases (le_iff _ _).mp hsu' with h | h
          · exact not_lt.mpr (le_of_lt (shf_lt_shf hV hV' (le_of_lt hVV) hu hsot (le_of_lt hVu) h))
          · rw [h]; exact lt_irrefl' _
        rcases hh with rfl | hh | hh
        · exact comps_psi_mem_of hfs (Or.inl rfl)
        · exact comps_psi_mem_of hfs (Or.inr (Or.inl (comps_sh_fwd hV hV' hVV hu hVu n y d hny hyot hh)))
        · have hs' : d ∈ comps u (add V (sub s V)) := by
            rwa [add_sub_cancel' hV hsot (le_of_lt hVs)]
          rcases comps_add u V (sub s V) d hs' with h1 | h1
          · rw [comps_nil_of_le hV (le_of_lt hVu)] at h1; simp at h1
          · have ih := comps_sh_fwd hV hV' hVV hu hVu n (sub s V) d (le_trans (size_sub_le s V) hns)
              (isOT_sub_sfx hsot V) h1
            refine comps_psi_mem_of hfs (Or.inr (Or.inr (Or.inl ?_)))
            obtain ⟨P, hP, _⟩ := add_eq_app_prefix V' (sh V V' (sub s V))
            show sh V V' d ∈ comps (shf V V' u) (add V' (sh V V' (sub s V)))
            rw [hP, comps_app]
            exact List.mem_append_right _ ih
      · have ih := comps_sh_fwd hV hV' hVV hu hVu n c d hnc hcot hc
        by_cases hVs : V < s
        · rw [sh_psi_gt hVs]; exact mem_comps_tail ih
        · rw [sh_psi_le hVs]; exact mem_comps_tail ih

/-- **`QVRAt` moves with `σ` from a level `u > V` to `f(u)`**, with no frame condition. -/
theorem qVRAt_sh_high {V V' a : T} {Lv : List T} {cv u : T} (hV : isOT V = true) (hV' : isOT V' = true)
    (hVV : V < V') (ha : isOT a = true) (hVa : V ≤ a) (hs : ∀ t ∈ Lv ++ [cv], Single t)
    (hp : (Lv ++ [cv]).Pairwise (fun a b => b ≤ a)) (hlev : V < a ∨ ∀ t ∈ Lv ++ [cv], V < lev t)
    (hu : isOT u = true) (hVu : V < u) (hQ : QVRAt a Lv cv u) :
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
      rw [comps_nil_of_le hV' (le_shf hV hV' hVV' hu (le_of_lt hVu))] at h0
      simp at h0
    · obtain ⟨g, hgs, rfl⟩ := comps_sh hV hV' hVV hu (le_of_lt hVu) hsfx g' hg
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
          refine ⟨ne_of_lt (shf_lt_shf hV hV' hVV' hu ha (le_of_lt hVu) huaLt), ?_⟩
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
      · right; right
        have hd' : d ∈ comps u (add V (sub a V)) := by rwa [add_sub_cancel' hV ha hVa]
        rcases comps_add u V (sub a V) d hd' with h1 | h1
        · rw [comps_nil_of_le hV (le_of_lt hVu)] at h1; simp at h1
        · have hdot : isOT d = true := isOT_of_mem_comps u (isOT_sub_sfx ha V) h1
          have hfwd := comps_sh_fwd hV hV' hVV hu hVu (size (sub a V)) (sub a V) d (Nat.le_refl _)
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

#print axioms comps_sh_fwd
#print axioms qVRAt_sh_high

end Ytosk.ACpF
