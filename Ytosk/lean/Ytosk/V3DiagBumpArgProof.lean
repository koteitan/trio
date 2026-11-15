import Ytosk.V3DiagBumpArg

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- A nonleaf child of a bump child has strictly smaller v-value than that bump child. -/
theorem bump_nonleaf_child_v_lt {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hJ : RowJ M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {c d e x : Nat} (hd : d ∈ children M c) (hb : col M d = bump M c)
    (he : e ∈ children M d) (hex : Anc0 M e x) (helt : e < x) :
    ρ.v e < ρ.v d := by
  have S := hX.toSInv
  have hc2 : entry M 2 c = 1 := S.bumpE2 c d hd hb
  have hc1 : entry M 1 c ≠ 0 := by intro h; have := S.r12 c h; omega
  obtain ⟨m, hm0, hm1⟩ := T2SrcIndex.own_parent_of_bump_child hX hJ hc1 (by omega) hd hb
  have hdc := (mem_children_iff.mp hd).2
  have hed := (mem_children_iff.mp he).2
  have hcM : c < M.length := by have := mem_children hd; omega
  have hdM := (mem_children hd).2
  have heM := (mem_children he).2
  have he1 : entry M 1 e < entry M 1 c := by
    by_contra hn
    have hleaf := (SInvX.loc hX).2.2.2 c d e hd hb he (by omega) |>.2.1
    have hh := anc0_leaf hleaf hex
    omega
  have hcm := hX.r1s c m hm0
  have he1m : entry M 1 e ≤ entry M 1 m := by omega
  have hm2 : entry M 2 m = 0 := by
    by_contra hn
    have hh : entry M 2 m = 1 := by have := S.z2 m; omega
    exact no_par1_of_e2 S.z1c hcM hh hm1
  have hme : Anc0 M m e := (anc0_of_par M 0 m c hm0).trans
    ((anc0_of_par M 0 c d hdc).trans (anc0_of_par M 0 d e hed))
  have hnext : e + 1 < M.length → entry M 0 m < entry M 0 (e + 1) := by
    intro _
    have hmx := hme.trans hex
    have ha := anc_between hmx (e + 1) (by have := hme.le; omega) (by omega)
    exact anc0_e0_lt ha (by have := hme.le; omega)
  have hle := T2SrcIndex.lower_return_value_le S hJ hC hG hm0 hm1 hdc (e1_of_col hb) hed heM hm2 he1m hnext
  have hmd := t_bump_par1 hd hb hm1
  have hd1 : entry M 1 d ≠ 0 := by rw [e1_of_col hb]; exact hc1
  have hlt := v_par1_lt hC hG hR (rk false d) d m le_rfl hdM hd1 hmd
  exact lt_of_le_of_lt hle hlt

private theorem cof_omega_nez {t : T} (hc : cof t = .omega) : t ≠ z := by
  intro he
  subst t
  contradiction

/-- Omega preserves omega cofinality as well as big cofinality. -/
theorem cof_omega_of_omega {G : T} (hot : isOT G = true) (hc : cof G = .omega) :
    cof (omega G) = .omega := by
  by_cases hsmall : G < E0
  · rw [omega_small hsmall]
    have hn := cof_omega_nez hc
    have hs : isSucc G = false := by
      apply Bool.eq_false_iff.mpr
      intro hs
      have hh := cof_of_isSucc hs
      rw [hc] at hh
      contradiction
    simp [cof, hn, hs, hc]
  · cases G with
    | z => contradiction
    | psi s b c =>
      rw [omega_big hot hsmall]
      by_cases hlo : (split b (psi (succ s) z z)).2 = z
      · rw [if_pos hlo]
        by_cases hcz : c = z
        · subst c
          have he := split_app (psi (succ s) z z) b
          rw [hlo, app_z_right] at he
          rw [app_z_right, he]
          exact hc
        · have hcc : cof c = .omega := by
            cases c with
            | z => exact False.elim (hcz rfl)
            | psi a b c => exact hc
          have hn : app (split b (psi (succ s) z z)).1 c ≠ z := by
            intro he; exact hcz (app_eq_z he).2
          have hca : cof (app (split b (psi (succ s) z z)).1 c) = .omega := by
            rw [cof_app _ hcz, hcc]
          have hs : isSucc (app (split b (psi (succ s) z z)).1 c) = false := by
            apply Bool.eq_false_iff.mpr
            intro hs
            have hh := cof_of_isSucc hs
            rw [hca] at hh
            contradiction
          simp [cof, hn, hs, hca]
      · rw [if_neg hlo]
        have hn : app (split b (psi (succ s) z z)).1 (psi s b c) ≠ z := by
          intro he; have hh := (app_eq_z he).2; contradiction
        have hca : cof (app (split b (psi (succ s) z z)).1 (psi s b c)) = .omega := by
          rw [cof_app _ (by simp), hc]
        have hs : isSucc (app (split b (psi (succ s) z z)).1 (psi s b c)) = false := by
          apply Bool.eq_false_iff.mpr
          intro hs
          have hh := cof_of_isSucc hs
          rw [hca] at hh
          contradiction
        simp [cof, hn, hs, hca]

private theorem cof_add_omega {A G : T} (hc : cof G = .omega) : cof (add A G) = .omega := by
  obtain ⟨P, he, _⟩ := add_eq_app_prefix A G
  rw [he, cof_app _ (cof_omega_nez hc)]
  exact hc

private theorem cof_sumN_snoc_omega {L : List T} {t : T}
    (hL : ∀ t ∈ L, isOT t = true) (ht : isOT t = true) (hc : cof t = .omega) :
    cof (sumN (L ++ [t])) = .omega := by
  rw [sumN_snoc_add hL ht]
  exact cof_add_omega hc

private theorem arg_bump_ot {M : Mat} {ρ : Valn} (hG : Good3 M ρ) (i j : Nat) :
    isOT (bumpTerm M ρ i j) = true := by
  unfold bumpTerm
  split
  · apply isOT_omega
    exact isOT_sumN _ (fun t ht => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
      exact hG.ot_o k (mem_children hk).2)
  · rfl

/-- Big cofinality returns through the bump step, including both omega layers. -/
theorem cof_v_last_bump_child_omega {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i j k : Nat} {J R K : List Nat} (hi : i < M.length)
    (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0)
    (hch : children M i = J ++ j :: R) (hjb : col M j = bump M i)
    (hR : ∀ e ∈ R, col M e ≠ bump M i) (hk : children M j = K ++ [k])
    (hc : cof (ρ.o k) = .omega) : cof (ρ.v i) = .omega := by
  have hkM : k < M.length := (mem_children (show k ∈ children M j by rw [hk]; simp)).2
  have hK : ∀ t ∈ K.map ρ.o, isOT t = true := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact hG.ot_o e (mem_children (show e ∈ children M j by rw [hk]; simp [he])).2
  have hGOT : isOT (sumN ((children M j).map ρ.o)) = true :=
    isOT_sumN _ (fun t ht => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact hG.ot_o e (mem_children he).2)
  have hGc : cof (sumN ((children M j).map ρ.o)) = .omega := by
    rw [hk, List.map_append, List.map_singleton]
    exact cof_sumN_snoc_omega hK (hG.ot_o k hkM) hc
  have hbc : cof (bumpTerm M ρ i j) = .omega := by
    simp only [bumpTerm, if_pos hjb]
    exact cof_omega_of_omega hGOT hGc
  have hJ : ∀ t ∈ one :: J.map (bumpTerm M ρ i) ++ [bumpTerm M ρ i j], isOT t = true := by
    intro t ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | ht) | rfl
    · exact isOT_one
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht; exact arg_bump_ot hG i e
    · exact arg_bump_ot hG i j
  have hz : ∀ t ∈ R.map (bumpTerm M ρ i), t = z := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    simp [bumpTerm, hR e he]
  have hEc : cof (sumN (one :: (children M i).map (bumpTerm M ρ i))) = .omega := by
    rw [hch]
    have he : one :: (J ++ j :: R).map (bumpTerm M ρ i) =
        (one :: J.map (bumpTerm M ρ i) ++ [bumpTerm M ρ i j]) ++ R.map (bumpTerm M ρ i) := by simp
    rw [he, sumN_append_zeros hJ _ hz]
    exact cof_sumN_snoc_omega (fun t ht => hJ t (List.mem_append_left _ ht)) (arg_bump_ot hG i j) hbc
  have hEOT : isOT (sumN (one :: (children M i).map (bumpTerm M ρ i))) = true := by
    apply isOT_sumN
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact isOT_one
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht; exact arg_bump_ot hG i e
  rw [(hC i hi).2]
  simp only [vRhs, if_neg h1, if_neg h2]
  rw [sf_ot (isOT_add (vOpt_ot hG hi) (isOT_omega hEOT))]
  exact cof_add_omega (cof_omega_of_omega hEOT hEc)


/-- Omega cofinality returns through every column step. -/
theorem colStep_cof_omega {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {c d : ColCall} (h : ColStep M c d) (hc : cof (valB ρ d.1 d.2) = .omega) :
    cof (valB ρ c.1 c.2) = .omega := by
  cases h with
  | @counted i e L hi hCL =>
    have hem : e ∈ CL M i := by rw [hCL]; simp
    have heM := (mem_children (cl_mem_children hem)).2
    obtain ⟨hs, hp⟩ := cl_vals hC hG hi
    have hs' : ∀ t ∈ L.map ρ.o ++ [ρ.o e], Single t := by simpa [hCL] using hs
    have hp' : (L.map ρ.o ++ [ρ.o e]).Pairwise (fun a b => b ≤ a) := by simpa [hCL] using hp
    obtain ⟨s, y, hsy⟩ := o_psi_form hC heM
    rw [show valB ρ true i = ρ.o i from rfl, o_cl_eq hC hG hi, hCL,
      List.map_append, List.map_singleton, sumN_snoc_dec hs' hp', spArg_app, hsy, spArg_single]
    apply cof_frame_omega (by rw [← hsy]; exact hG.ot_o e heM)
    simpa only [valB, ← hsy] using hc
  | @uncounted i hi hCL =>
    change cof (ρ.v i) = .omega at hc
    have hn := cof_omega_nez hc
    have hs : isSucc (ρ.v i) = false := by
      apply Bool.eq_false_iff.mpr
      intro hs
      have hh := cof_of_isSucc hs
      rw [hc] at hh
      contradiction
    rw [show valB ρ true i = ρ.o i from rfl, o_cl_eq hC hG hi, hCL]
    change cof (psi (ρ.v i) z z) = .omega
    simp [cof, hn, hs, hc]
  | upgrade hi h1 h2 hu =>
    have hv := v_upg_eq hC hi h1 h2 hu (vOpt_ot hG hi)
      (fun _ _ _ k hk => hG.ot_o k (mem_children hk).2)
    simpa only [valB, hv] using hc
  | bump hi h1 h2 hch hb hR hk =>
    exact cof_v_last_bump_child_omega hC hG hi h1 h2 hch hb hR hk hc

theorem colPath_cof_omega {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {c d : ColCall} (h : ColPath M c d) (hc : cof (valB ρ d.1 d.2) = .omega) :
    cof (valB ρ c.1 c.2) = .omega := by
  induction h with
  | refl => exact hc
  | tail _ hs ih => exact ih (colStep_cof_omega hC hG hs hc)

/-- All ancestors of the type-1 bad root have o-values of omega cofinality. -/
theorem badRoot_ancestor_cof_omega {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {x r e : Nat} (hx : x + 1 = M.length) (h1 : par M 1 x = some r)
    (hx2 : entry M 2 x = 0) (her : Anc0 M e r) : cof (ρ.o e) = .omega := by
  have hp := ancestor_path_hits_badRoot hX hR hx h1 hx2 her
  exact colPath_cof_omega hC hG hp (badRoot_cof_omega hX hC hG hR hx h1 hx2)

/-- When the last counted child's index is smaller, the parent argument keeps its cofinality. -/
theorem bump_arg_cof_omega_of_child {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {d e : Nat} {L : List Nat} (hdM : d < M.length) (hCL : CL M d = L ++ [e])
    (hlev : ρ.v e < ρ.v d) (hc : cof (ρ.o e) = .omega) :
    cof (spArg (ρ.v d) z (sumN ((CL M d).map ρ.o))) = .omega := by
  have hem : e ∈ CL M d := by rw [hCL]; simp
  have heM := (mem_children (cl_mem_children hem)).2
  obtain ⟨hs, hp⟩ := cl_vals hC hG hdM
  have hs' : ∀ t ∈ L.map ρ.o ++ [ρ.o e], Single t := by simpa [hCL] using hs
  have hp' : (L.map ρ.o ++ [ρ.o e]).Pairwise (fun a b => b ≤ a) := by simpa [hCL] using hp
  obtain ⟨s, y, hsy⟩ := o_psi_form hC heM
  have hsV : s = ρ.v e := by
    obtain ⟨Y, ho⟩ := o_form hC hG heM
    rw [hsy] at ho
    exact (T.psi.inj ho).1
  rw [hCL, List.map_append, List.map_singleton, sumN_snoc_dec hs' hp', spArg_app, hsy, spArg_single]
  have hnt : ¬ (lt (spArg (ρ.v d) z (sumN (L.map ρ.o))) y = true ∧
      lt (psi (ρ.v d) z z) (psi s y z) = true) := by
    intro ht
    exact not_lt_of_trig ht.2 (by rw [hsV]; exact hlev)
  rw [step, if_neg hnt]
  exact cof_add_omega (by simpa only [← hsy, valB] using hc)

/-- A strict ancestor of the bad root which is a bump child has an omega-cofinal argument. -/
theorem bump_ancestor_argument_cof_omega {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hJ : RowJ M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {x r c d : Nat} (hx : x + 1 = M.length) (h1 : par M 1 x = some r)
    (hx2 : entry M 2 x = 0) (hdr : Anc0 M d r) (hdrlt : d < r)
    (hd : d ∈ children M c) (hb : col M d = bump M c) :
    cof (spArg (ρ.v d) z (sumN ((CL M d).map ρ.o))) = .omega := by
  have hrx : r < x := par_lt M 1 x r h1
  have hrM : r < M.length := by omega
  obtain ⟨e, he, her⟩ := child_toward hdr (by omega) hrM
  have hex := her.trans (anc0_of_par M 1 r x h1)
  have heLt : e < x := by have := her.le; omega
  have hcnt := bump_child_children_counted hX hJ hd hb e he
  have heCL : e ∈ CL M d := List.mem_filter.mpr ⟨he, by simpa using hcnt⟩
  have hmax := children_le_of_anc_last hex hx (mem_children_iff.mp he).2
  have hCL := split_last_max _ e (cl_sorted M d) heCL
    (fun k hk => hmax k (cl_mem_children hk))
  have hlev := bump_nonleaf_child_v_lt hX hJ hC hG hR hd hb he hex heLt
  have hcof := badRoot_ancestor_cof_omega hX hC hG hR hx h1 hx2 her
  exact bump_arg_cof_omega_of_child hC hG (mem_children hd).2 hCL hlev hcof

/-- The argument-separation leaf follows from the existing good-valuation leaf alone. -/
theorem hDiagBumpArgNe_holds (hGood : WfCofH2.HGood3) : HDiagBumpArgNe := by
  intro A tA a b μ hcase r hr ρ rk hC hR c d hpd hdr hdrlt hb Bd Br hoD hoR
  have ht := hDiagT1_of_RP (rpType_holds hGood) A tA a b μ hcase
  obtain ⟨hA, hS, hne, _, _, _⟩ := hcase
  have hG := hGood A ρ rk hA hS hne hC hR
  obtain ⟨hX, hJ⟩ := sInvXJ_std hA hS
  have hlen : 0 < A.length := List.length_pos_of_ne_nil hne
  have hx : A.length - 1 + 1 = A.length := by omega
  have hx2 : entry A 2 (A.length - 1) = 0 := by
    unfold lastTy at ht
    split at ht <;> omega
  have h1 : par A 1 (A.length - 1) = some r := by simpa only [BRoot, ht] using hr
  have hrx : r < A.length - 1 := par_lt A 1 _ r h1
  have hdM : d < A.length := by omega
  have hdm : d ∈ children A c := mem_children_iff.mpr ⟨hdM, hpd⟩
  have hdarg := bump_ancestor_argument_cof_omega hX hJ hC hG hR hx h1 hx2 hdr hdrlt hdm hb
  have heD : Bd = spArg (ρ.v d) z (sumN ((CL A d).map ρ.o)) :=
    (T.psi.inj (hoD.symm.trans (o_cl_eq hC hG hdM))).2.1
  have hcD : cof Bd = .omega := by rw [heD]; exact hdarg
  obtain ⟨Br', hor, _, hcr⟩ := badRoot_argument_cof hX hC hG hR hx h1 hx2
  have heR : Br = Br' := (T.psi.inj (hoR.symm.trans hor)).2.1
  have hcR : cof Br = .big (ρ.v r) := by rw [heR]; exact hcr
  intro he
  rw [he, hcR] at hcD
  contradiction

/-- The earlier top-node residual is also discharged by argument separation. -/
theorem hDiagStepBumpTop_holds (hGood : WfCofH2.HGood3) : HDiagStepBumpTop :=
  hDiagStepBumpTop_of_argNe hGood (hDiagBumpArgNe_holds hGood)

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

/-- Surjectivity with four cofinality leaves; bump-ancestor argument separation is proved. -/
theorem translation_surj_res36
    (hE : WfCofH3.HEngPath)
    (hG0 : WfCofC5.HCntAtG0) (hSt : WfCofC5.HCntStep0)
    (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res35 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP hE
    (hDiagBumpArgNe_holds (hGood3_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP))
    hG0 hSt hC hot hvN hlt

end

#print axioms bump_nonleaf_child_v_lt
#print axioms cof_omega_of_omega
#print axioms cof_v_last_bump_child_omega
#print axioms colStep_cof_omega
#print axioms colPath_cof_omega
#print axioms badRoot_ancestor_cof_omega
#print axioms bump_arg_cof_omega_of_child
#print axioms bump_ancestor_argument_cof_omega
#print axioms hDiagStepBumpTop_holds
#print axioms hDiagBumpArgNe_holds
#print axioms translation_surj_res36

end Ytosk.V3Main.SeedPF
