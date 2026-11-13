import Ytosk.V3C2Kids6

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- Appending a standard suffix to the left summand does not lose components of the old sum. -/
private theorem kag_comps_add_prefix (u : T) : ∀ (V W R : T), isOT (app V W) = true →
    ∀ d ∈ comps u (add V R), d ∈ comps u (add (app V W) R)
  | z, W, R, _, d, hd => by
    simp only [app_z, add_z_left] at hd ⊢
    obtain ⟨P, he, _⟩ := add_eq_app_prefix W R
    rw [he, comps_app]
    exact List.mem_append_right _ hd
  | psi s y c, W, z, _, d, hd => by
    simp only [add_z_right, comps_app] at hd ⊢
    exact List.mem_append_left _ hd
  | psi s y c, W, psi v x f, hVW, d, hd => by
    rw [app_psi]
    rw [add_psi_psi] at hd ⊢
    by_cases hlt : psi s y z < psi v x z
    · rw [if_pos hlt] at hd ⊢
      exact hd
    · rw [if_neg hlt] at hd ⊢
      have hsfx : isOT (app c W) = true := isOT_rest hVW
      simp only [comps, List.mem_append] at hd ⊢
      rcases hd with hd | hd
      · exact Or.inl hd
      · exact Or.inr (kag_comps_add_prefix u c W (psi v x f) hsfx d hd)

/-- Simultaneous component bounds for the substitution and its subscript map. -/
private theorem kag_prefix_aux {V V' u W : T}
    (hV : isOT V = true) (hV' : isOT V' = true) (huV : u ≤ V)
    (hVV : V < V') (hW : V' = app V W) : ∀ n,
    (∀ t, size t ≤ n → isOT t = true → ∀ d ∈ comps u t,
      d ≤ sh V V' t ∨ ∃ d' ∈ comps u (sh V V' t), d ≤ d') ∧
    (∀ a, size a ≤ n → isOT a = true → V ≤ a → ∀ d ∈ comps u a,
      d ≤ psi (shf V V' a) z z ∨ ∃ d' ∈ comps u (shf V V' a), d ≤ d') := by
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
        d ≤ sh V V' t ∨ ∃ d' ∈ comps u (sh V V' t), d ≤ d' := by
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
            exact Or.inr ⟨sh V V' y, comps_psi_mem_of hfu (Or.inl rfl), le_sh hV hV' (le_of_lt hVV) hy⟩
          · rcases ih.1 y hyn hy d hd with hle | ⟨d', hd', hle⟩
            · exact Or.inr ⟨sh V V' y, comps_psi_mem_of hfu (Or.inl rfl), hle⟩
            · exact Or.inr ⟨d', comps_psi_mem_of hfu (Or.inr (Or.inl hd')), hle⟩
          · rcases ih.2 s hsn hs (le_of_lt hVs) d hd with hle | ⟨d', hd', hle⟩
            · exact Or.inl (le_trans hle (psi_le_psi_anyG (le_refl _)))
            · exact Or.inr ⟨d', comps_psi_mem_of hfu (Or.inr (Or.inr (Or.inl hd'))), hle⟩
          · rcases ih.1 c hcn hc d hd with hle | ⟨d', hd', hle⟩
            · exact Or.inl (le_trans hle (le_of_lt (rest_lt hnew)))
            · exact Or.inr ⟨d', mem_comps_tail hd', hle⟩
        · rw [sh_psi_le hVs] at hnew ⊢
          simp only [comps, List.mem_append] at hd
          rcases hd with hhead | htail
          · right
            refine ⟨d, ?_, le_refl _⟩
            simp only [comps, List.mem_append]
            exact Or.inl hhead
          · rcases ih.1 c hcn hc d htail with hle | ⟨d', hd', hle⟩
            · exact Or.inl (le_trans hle (le_of_lt (rest_lt hnew)))
            · exact Or.inr ⟨d', mem_comps_tail hd', hle⟩
    refine ⟨hsh, ?_⟩
    intro a hn ha hVa d hd
    by_cases hlev : V < lev a
    · rw [shf_eq_sh hV hV' hVV hlev]
      rcases hsh a hn ha d hd with hle | hcomp
      · exact Or.inl (le_trans hle (le_of_lt (lt_Om_self _)))
      · exact Or.inr hcomp
    · have hhead := lev_le_of_le (head_sub_le ha V)
      have hlevsub : lev (sub a V) ≤ lev a := by
        have he : ∀ t : T, lev (head t) = lev t := by intro t; cases t <;> rfl
        simpa only [he] using hhead
      have hfix : sh V V' (sub a V) = sub a V :=
        sh_fix (isOT_sub_sfx ha V) (not_lt.mpr (le_trans hlevsub (le_of_not_gt hlev)))
      have hrec := add_sub_cancel' hV ha hVa
      have hOT : isOT (app V W) = true := by rw [← hW]; exact hV'
      have hsurv : d ∈ comps u (add (app V W) (sub a V)) :=
        kag_comps_add_prefix u V W (sub a V) hOT d (by rw [hrec]; exact hd)
      right
      refine ⟨d, ?_, le_refl _⟩
      unfold shf
      rw [hfix, hW]
      exact hsurv

theorem kag2_first_of_prefix {V V' a u W : T}
    (hV : isOT V = true) (hV' : isOT V' = true) (ha : isOT a = true) (hu : isOT u = true)
    (hf : isOT (shf V V' a) = true) (huV : u ≤ V) (hVa : V ≤ a) (hVV' : V < V') (hW : V' = app V W) :
    ∀ d ∈ comps u a, d ≤ psi (shf V V' a) z z ∨ ∃ d' ∈ comps u (shf V V' a), d ≤ d' :=
  (kag_prefix_aux hV hV' huV hVV' hW (size a)).2 a (Nat.le_refl _) ha hVa

#print axioms kag2_first_of_prefix

/-- KAG2 with its first field required only outside the standard prefix case. -/
def KAG2P (V V' a : T) (Lv : List T) (cv u : T) : Prop :=
  ((¬ (isOT V = true ∧ isOT V' = true ∧ isOT a = true ∧ isOT u = true ∧ isOT (shf V V' a) = true ∧
      u ≤ V ∧ V ≤ a ∧ V < V' ∧ ∃ W, V' = app V W)) →
    ∀ d ∈ comps u a, d ≤ psi (shf V V' a) z z ∨ ∃ d' ∈ comps u (shf V V' a), d ≤ d') ∧
    (∀ s y, cv = psi s y z → V < s → ∀ n, ∀ g ∈ compsAN V u n (sub s V),
      g ≤ psi s z z ∨ g ≤ spArg a z (sumN Lv) ∨ ∃ m, ∃ d ∈ compsAN V u m (sub a V), g ≤ d)

theorem kAG2_of_P {V V' a : T} {Lv : List T} {cv u : T} (h : KAG2P V V' a Lv cv u) :
    KAG2 V V' a Lv cv u := by
  refine ⟨?_, h.2⟩
  by_cases hp : isOT V = true ∧ isOT V' = true ∧ isOT a = true ∧ isOT u = true ∧
      isOT (shf V V' a) = true ∧ u ≤ V ∧ V ≤ a ∧ V < V' ∧ ∃ W, V' = app V W
  · obtain ⟨hV, hV', ha, hu, hf, huV, hVa, hVV, W, hW⟩ := hp
    exact kag2_first_of_prefix hV hV' ha hu hf huV hVa hVV hW
  · exact h.1 hp

theorem t2VRAK_KAG2_of_P {M : Mat} (h : T2VRAK KAG2P M) : T2VRAK KAG2 M :=
  fun r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV =>
    kAG2_of_P (h r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV)

#print axioms kAG2_of_P

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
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
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP

/-- **Order preservation of the translation below SRO** from the current residuals (`SeedVFResV3R21`). -/
theorem translation_order_res30
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res29 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hVF21
    hK6
    hC2R4 hFD hQNd hSC hCopy hVD
    (fun M ρ rk C hz h2 => t2VRAK_KAG2_of_P (hAGP M ρ rk C hz h2)) hA hB hAS hBE hlt

/-- **Surjectivity of the translation below SRO** from the current residuals and `EvalFSNZ 2`. -/
theorem translation_surj_res30 (hFS : EvalFSNZ 2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res29 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hVF21
    hK6
    hC2R4 hFD hQNd hSC hCopy hVD
    (fun M ρ rk C hz h2 => t2VRAK_KAG2_of_P (hAGP M ρ rk C hz h2)) hFS hot hvN hlt

end

#print axioms translation_order_res30
#print axioms translation_surj_res30

end Ytosk.V3Main.SeedPF
