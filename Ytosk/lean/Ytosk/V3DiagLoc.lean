import Ytosk.V3DiagStepBumpTop

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- Big cofinality already forces the head index above its cofinality index. -/
theorem cof_big_head_index {G μ s b c : T} (hot : isOT G = true) (hc : cof G = .big μ)
    (he : G = psi s b c) : μ < s := by
  have hh := lev_le_of_le (om_le_head_of_cof hot hc)
  rw [he] at hh
  change succ μ ≤ s at hh
  exact lt_of_lt_of_le (lt_succ_self μ) hh

/-- No additional passing hypothesis is needed for omega on a standard term of big cofinality. -/
theorem cof_omega_big {G μ : T} (hot : isOT G = true) (hc : cof G = .big μ) :
    cof (omega G) = .big μ :=
  cof_omega_pass hot hc (fun _ _ _ he hc => cof_big_head_index hot hc he)

private theorem cof_add_right {A G μ : T} (hc : cof G = .big μ) : cof (add A G) = .big μ := by
  obtain ⟨P, he, _⟩ := add_eq_app_prefix A G
  rw [he, cof_app _ (cof_big_ne_z hc)]
  exact hc

private theorem cof_sumN_snoc {L : List T} {t μ : T}
    (hL : ∀ t ∈ L, isOT t = true) (ht : isOT t = true) (hc : cof t = .big μ) :
    cof (sumN (L ++ [t])) = .big μ := by
  rw [sumN_snoc_add hL ht]
  exact cof_add_right hc

private theorem loc_bump_ot {M : Mat} {ρ : Valn} (hG : Good3 M ρ) (i j : Nat) :
    isOT (bumpTerm M ρ i j) = true := by
  unfold bumpTerm
  split
  · apply isOT_omega
    exact isOT_sumN _ (fun t ht => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
      exact hG.ot_o k (mem_children hk).2)
  · rfl

/-- Big cofinality returns through the bump step, including both omega layers. -/
theorem cof_v_last_bump_child {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i j k : Nat} {J R K : List Nat} (hi : i < M.length)
    (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0)
    (hch : children M i = J ++ j :: R) (hjb : col M j = bump M i)
    (hR : ∀ e ∈ R, col M e ≠ bump M i) (hk : children M j = K ++ [k])
    {μ : T} (hc : cof (ρ.o k) = .big μ) : cof (ρ.v i) = .big μ := by
  have hkM : k < M.length := (mem_children (show k ∈ children M j by rw [hk]; simp)).2
  have hK : ∀ t ∈ K.map ρ.o, isOT t = true := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact hG.ot_o e (mem_children (show e ∈ children M j by rw [hk]; simp [he])).2
  have hGOT : isOT (sumN ((children M j).map ρ.o)) = true :=
    isOT_sumN _ (fun t ht => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact hG.ot_o e (mem_children he).2)
  have hGc : cof (sumN ((children M j).map ρ.o)) = .big μ := by
    rw [hk, List.map_append, List.map_singleton]
    exact cof_sumN_snoc hK (hG.ot_o k hkM) hc
  have hbc : cof (bumpTerm M ρ i j) = .big μ := by
    simp only [bumpTerm, if_pos hjb]
    exact cof_omega_big hGOT hGc
  have hJ : ∀ t ∈ one :: J.map (bumpTerm M ρ i) ++ [bumpTerm M ρ i j], isOT t = true := by
    intro t ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | ht) | rfl
    · exact isOT_one
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht; exact loc_bump_ot hG i e
    · exact loc_bump_ot hG i j
  have hz : ∀ t ∈ R.map (bumpTerm M ρ i), t = z := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    simp [bumpTerm, hR e he]
  have hEc : cof (sumN (one :: (children M i).map (bumpTerm M ρ i))) = .big μ := by
    rw [hch]
    have he : one :: (J ++ j :: R).map (bumpTerm M ρ i) =
        (one :: J.map (bumpTerm M ρ i) ++ [bumpTerm M ρ i j]) ++ R.map (bumpTerm M ρ i) := by simp
    rw [he, sumN_append_zeros hJ _ hz]
    exact cof_sumN_snoc (fun t ht => hJ t (List.mem_append_left _ ht)) (loc_bump_ot hG i j) hbc
  have hEOT : isOT (sumN (one :: (children M i).map (bumpTerm M ρ i))) = true := by
    apply isOT_sumN
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact isOT_one
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht; exact loc_bump_ot hG i e
  rw [(hC i hi).2]
  simp only [vRhs, if_neg h1, if_neg h2]
  rw [sf_ot (isOT_add (vOpt_ot hG hi) (isOT_omega hEOT))]
  exact cof_add_right (cof_omega_big hEOT hEc)

theorem cof_o_argument_last_counted {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i e : Nat} {L : List Nat} (hi : i < M.length) (hCL : CL M i = L ++ [e])
    {μ : T} (hc : cof (ρ.o e) = .big μ) :
    cof (spArg (ρ.v i) z (sumN ((CL M i).map ρ.o))) = .big μ := by
  have hem : e ∈ CL M i := by rw [hCL]; simp
  have heM := (mem_children (cl_mem_children hem)).2
  obtain ⟨hs, hp⟩ := cl_vals hC hG hi
  have hs' : ∀ t ∈ L.map ρ.o ++ [ρ.o e], Single t := by simpa [hCL] using hs
  have hp' : (L.map ρ.o ++ [ρ.o e]).Pairwise (fun a b => b ≤ a) := by simpa [hCL] using hp
  obtain ⟨s, y, hsy⟩ := o_psi_form hC heM
  rw [hCL, List.map_append, List.map_singleton, sumN_snoc_dec hs' hp', spArg_app, hsy, spArg_single]
  apply cof_step (by rw [← hsy]; exact hG.ot_o e heM)
  rwa [← hsy]

/-- The column walk is contained in the evaluator's dependency relation. -/
theorem colStep_dep {M : Mat} {x : Nat} {c d : ColCall} (h : ColStep M c d)
    (hd : DepX M x d.1 d.2) : DepX M x c.1 c.2 := by
  cases h with
  | @counted i e L hi hCL =>
    have hem : e ∈ CL M i := by rw [hCL]; simp
    have hc : Counted M i e := by simpa using (List.mem_filter.mp hem).2
    exact DepX.ochild (cl_mem_children hem) hc.1 hc.2 hd
  | uncounted => exact DepX.ov hd
  | upgrade _ h1 h2 hu => exact DepX.vupg h1 h2 hu hd
  | bump _ h1 h2 hch hb _ hk =>
    exact DepX.vbump h1 h2 (by rw [hch]; simp) hb (by rw [hk]; simp) hd

theorem colPath_dep {M : Mat} {x : Nat} {c d : ColCall} (h : ColPath M c d)
    (hd : DepX M x d.1 d.2) : DepX M x c.1 c.2 := by
  induction h with
  | refl => exact hd
  | tail _ hs ih => exact ih (colStep_dep hs hd)

/-- Every column step returns big cofinality; counted o-frames need their index above it. -/
theorem colStep_cof_big {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {c d : ColCall} (h : ColStep M c d) {μ : T}
    (hlev : c.1 = true → μ < ρ.v c.2) (hc : cof (valB ρ d.1 d.2) = .big μ) :
    cof (valB ρ c.1 c.2) = .big μ := by
  cases h with
  | counted hi hCL =>
    have harg := cof_o_argument_last_counted hC hG hi hCL hc
    rw [show valB ρ true _ = ρ.o _ from rfl, o_cl_eq hC hG hi]
    exact cof_psi_pass (cof_big_ne_z harg) harg (hlev rfl)
  | uncounted hi hCL =>
    change cof (ρ.v _) = .big μ at hc
    rw [show valB ρ true _ = ρ.o _ from rfl, o_cl_eq hC hG hi, hCL]
    change cof (psi (ρ.v _) z z) = .big μ
    unfold cof
    rw [if_pos rfl, if_neg (cof_big_ne_z hc), if_neg (by rw [not_succ_of_cof_big hc]; simp)]
    exact hc
  | upgrade hi h1 h2 hu =>
    have hv := v_upg_eq hC hi h1 h2 hu (vOpt_ot hG hi)
      (fun _ _ _ k hk => hG.ot_o k (mem_children hk).2)
    simpa only [valB, hv] using hc
  | bump hi h1 h2 hch hb hR hk =>
    exact cof_v_last_bump_child hC hG hi h1 h2 hch hb hR hk hc

/-- On a path to the last o-call, upgrades cannot go backwards to an ancestor. -/
theorem colStep_index_le {M : Mat} {x : Nat} (S : SInv M) (hx : x + 1 = M.length)
    {rk : Bool → Nat → Nat} (hR : Rk M rk) {c d : ColCall}
    (h : ColStep M c d) (hd : DepX M x d.1 d.2) : c.2 ≤ d.2 := by
  cases h with
  | @counted i e L hi hCL =>
    have hem : e ∈ CL M i := by rw [hCL]; simp
    exact le_of_lt (mem_children (cl_mem_children hem)).1
  | uncounted => exact le_rfl
  | @upgrade i k hi h1 h2 hu =>
    have hkM := upg_lt hi hu
    have hkx : k < x := by
      have hkne : k ≠ x := by intro he; subst k; exact WfQnL4.not_depX_vx hR (by omega) hd
      omega
    have hT := (chg_struct hx S.r0p S.z2 S.sibDec S.z1c S.uat S.uab (depX_chgX hd)).1 rfl hkx
    obtain ⟨_, _, _, _, hcase⟩ := upg_spec hu
    rcases hcase with he | ⟨ha, hki⟩
    · omega
    · exact False.elim (no_anc_upg hx S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hT hkx hu ha hki)
  | @bump i j k J R K hi h1 h2 hch hb hR hk =>
    have hjm : j ∈ children M i := by rw [hch]; simp
    have hkm : k ∈ children M j := by rw [hk]; simp
    have := (mem_children hjm).1
    have := (mem_children hkm).1
    omega

/-- Below the bad root, big cofinality propagates backwards along the entire column path. -/
theorem colPath_cof_big {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (S : SInv M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {x r : Nat} (hx : x + 1 = M.length) (h1 : par M 1 x = some r)
    (hox : cof (ρ.o x) = .big (ρ.v r)) {c : ColCall}
    (hp : ColPath M c (true, x)) (hrc : r < c.2) :
    cof (valB ρ c.1 c.2) = .big (ρ.v r) := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact hox
  | @head c d hs hpath ih =>
    have hdD : DepX M x d.1 d.2 := colPath_dep hpath DepX.leaf
    have hcD := colStep_dep hs hdD
    have hcd := colStep_index_le S hx hR hs hdD
    have hdc : r < d.2 := by omega
    apply colStep_cof_big hC hG hs ?_ (ih hdc)
    intro hcO
    have hcM := (WfQnL4.depX_rk hR (by omega) hcD).1
    have hcx : c.2 ≤ x := by omega
    have hrA := anc0_of_par M 1 r x h1
    have hiR := hiR_dep hx S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 hcD hrc
    exact v_chain_lt hC hG hR c.2 hrc hcM (anc_between hrA c.2 (by omega) hcx) hiR

/-- For a type-1 last column, reaching its v-call necessarily passes its o-call. -/
theorem colPath_to_last_o {M : Mat} (hX : SInvX M) {x i : Nat}
    (hx : x + 1 = M.length) (hx2 : entry M 2 x = 0) (he : EndAt M i x) :
    ColPath M (true, i) (true, x) := by
  have hreach := colReach_of_endAt hX he (by omega)
  rcases hreach with hp | ⟨p, _, _, hb, _⟩
  · rcases hp.cases_tail with hh | ⟨c, hp, hs⟩
    · cases hh
    · cases hs with
      | uncounted => exact hp
      | upgrade _ _ _ hu =>
        have hh := upg_target_e2 hu
        rw [hx2] at hh
        omega
  · have hh : entry M 2 x = 1 := e2_of_col hb
    omega

/-- In every type-1 matrix, the bad root's argument has big cofinality indexed by its v-value. -/
theorem badRoot_argument_cof {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    {x r : Nat} (hx : x + 1 = M.length) (h1 : par M 1 x = some r) (hx2 : entry M 2 x = 0) :
    ∃ B, ρ.o r = psi (ρ.v r) B z ∧ B ≠ z ∧ cof B = .big (ρ.v r) := by
  have S := hX.toSInv
  have hrx : r < x := par_lt M 1 x r h1
  have hrM : r < M.length := by omega
  have hrA := anc0_of_par M 1 r x h1
  have he : EndAt M r x := by
    refine ⟨hrA.le, (fun t hrt htx => anc_between hrA t hrt htx), ?_⟩
    intro hh
    have := anc0_lt_len hh (by omega : r ≠ x + 1)
    omega
  have hp := colPath_to_last_o hX hx hx2 he
  have hox : cof (ρ.o x) = .big (ρ.v r) := by
    rw [o_last_t1 hx hC hG h1 (by have := par1_entry_lt h1; omega) hx2]
    exact cof_omega_succ _
  have hnot : ¬ DepX M x false r := by
    have hre : r + (x - r) = x := by omega
    have hh := not_depX_v_r1 (r := r) (L := x - r) (by omega : r + (x - r) + 1 = M.length)
      S.r0p S.z2 S.sibDec S.z1c S.uat S.uab (by simpa only [hre] using h1)
      (by simpa only [hre] using hx2)
    simpa only [hre] using hh
  rcases hp.cases_head with hh | ⟨c, hs, htail⟩
  · have := congrArg Prod.snd hh
    omega
  · cases hs with
    | @counted i e L hi hCL =>
      have hem : e ∈ CL M r := by rw [hCL]; simp
      have hre := (mem_children (cl_mem_children hem)).1
      have hecof := colPath_cof_big S hC hG hR hx h1 hox htail hre
      have harg := cof_o_argument_last_counted hC hG hrM hCL hecof
      exact ⟨_, o_cl_eq hC hG hrM, cof_big_ne_z harg, harg⟩
    | uncounted hi hCL =>
      exact False.elim (hnot (colPath_dep htail DepX.leaf))

/-- The diagonal local leaf is a theorem from the existing good-valuation leaf. -/
theorem hDiagLoc_holds (hGood : WfCofH2.HGood3) : WfCofC2.HDiagLoc := by
  intro A tA a b μ hcase r hr ρ rk hC hR
  have ht := hDiagT1_of_RP (rpType_holds hGood) A tA a b μ hcase
  obtain ⟨hA, hS, hne, _, _, _⟩ := hcase
  have hG := hGood A ρ rk hA hS hne hC hR
  have hlen : 0 < A.length := List.length_pos_of_ne_nil hne
  have hx : A.length - 1 + 1 = A.length := by omega
  have hx2 : entry A 2 (A.length - 1) = 0 := by
    unfold lastTy at ht
    split at ht
    · omega
    · omega
  have h1 : par A 1 (A.length - 1) = some r := by
    simpa only [BRoot, ht] using hr
  obtain ⟨B, ho, hB, hc⟩ := badRoot_argument_cof (sInvXJ_std hA hS).1 hC hG hR hx h1 hx2
  exact ⟨ρ.v r, B, ho, hB, hc⟩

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

/-- Surjectivity with HDiagLoc discharged and seven remaining cofinality leaves. -/
theorem translation_surj_res33
    (hG : WfCofH2.HGood3)
    (hE : WfCofH3.HEngPath) (hRS : WfCofH3.HRootSP)
    (hBT : HDiagStepBumpTop)
    (hG0 : WfCofC5.HCntAtG0) (hSt : WfCofC5.HCntStep0)
    (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res30L hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    hG (hDiagT1_of_RP (rpType_holds hG)) hE hRS (hDiagLoc_holds hG) (hDiagStep_of_BT hBT hG) hG0 hSt (hNoSucc1_of_RP (rpType_holds hG)) hC hot hvN hlt



end

#print axioms cof_big_head_index
#print axioms cof_omega_big
#print axioms cof_v_last_bump_child
#print axioms cof_o_argument_last_counted
#print axioms colStep_dep
#print axioms colPath_dep
#print axioms colStep_cof_big
#print axioms colStep_index_le
#print axioms colPath_cof_big
#print axioms colPath_to_last_o
#print axioms badRoot_argument_cof
#print axioms hDiagLoc_holds
#print axioms translation_surj_res33

end Ytosk.V3Main.SeedPF
