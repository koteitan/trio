import Ytosk.V3RPReach

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- A zero v-call is the type-0 stop, rather than a successor-argument step. -/
def colCallValue (ρ : Valn) (c : ColCall) : Bool :=
  if c.1 then rpArg (ρ.o c.2)
  else if ρ.v c.2 = z then true else rpSucc (ρ.v c.2)

theorem rpSucc_of_isSucc {t : T} (hs : isSucc t = true) : rpSucc t = false := by
  have hl : last t = one := by simpa only [isSucc, beq_iff_eq] using hs
  rw [← rpSucc_last t, hl]
  decide

theorem rpArg_psi_zero (v : T) :
    rpArg (psi v z z) = (if v = z then true else rpSucc v) := by
  by_cases hv : v = z
  · subst v; decide
  · have ht : isSucc (psi v z z) = false := by simp [isSucc, last, one, hv]
    rw [rpArg, ht]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hs : isSucc v = true
    · simp [rpSucc, hv, hs, rpSucc_of_isSucc hs]
    · have hsf : isSucc v = false := Bool.eq_false_iff.mpr hs
      simp [rpSucc, hv, hsf]

theorem rpArg_o {M : Mat} {ρ : Valn} (hC : Cons M ρ) {i : Nat} (hi : i < M.length) :
    rpArg (ρ.o i) = (if ρ.o i = one then true else rpSucc (ρ.o i)) := by
  obtain ⟨s, y, he⟩ := o_psi_form hC hi
  rw [he, rpArg_single]

private theorem bump_v_ne_zero {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {i : Nat} (hi : i < M.length) (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0) : ρ.v i ≠ z := by
  obtain ⟨s, y, hv, _, _⟩ := v_bump_form hC hi h1 h2 (vOpt_ot hG hi)
    (fun _ _ _ k hk => hG.ot_o k (mem_children hk).2)
  rw [hv]
  exact add_ne_z_right _ (by simp)

/-- Every structural step preserves the result, including the type-0 stop flag. -/
theorem colStep_value {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {c d : ColCall} (h : ColStep M c d) : colCallValue ρ c = colCallValue ρ d := by
  cases h with
  | @counted i e L hi hCL =>
    have hn : CL M i ≠ [] := by rw [hCL]; simp
    have ha := ne_of_gt (arg_lt_of_cl hC hG hi hn)
    have hs : isSucc (ρ.o i) = false := by
      rw [o_cl_eq hC hG hi]
      simp [isSucc, last, one, ha]
    simp only [colCallValue, Bool.false_eq_true, ↓reduceIte, rpArg, hs]
    rw [rp_o_counted hC hG hi hCL]
    have heM : e < M.length := (mem_children (List.mem_filter.mp (show e ∈ CL M i by rw [hCL]; simp)).1).2
    exact (rpArg_o hC heM).symm
  | uncounted hi hCL =>
    simp only [colCallValue, Bool.false_eq_true, ↓reduceIte]
    rw [o_cl_eq hC hG hi, hCL]
    simpa only [List.map_nil, sumN, List.foldl_nil, spArg] using rpArg_psi_zero (ρ.v _)
  | upgrade hi h1 h2 hu =>
    have hv := v_upg_eq hC hi h1 h2 hu (vOpt_ot hG hi)
      (fun _ _ _ k hk => hG.ot_o k (mem_children hk).2)
    simp only [colCallValue, Bool.false_eq_true, ↓reduceIte, hv]
  | @bump i j k J R K hi h1 h2 hch hjb hR hk =>
    have hv := bump_v_ne_zero hC hG hi h1 h2
    simp only [colCallValue, Bool.false_eq_true, ↓reduceIte, if_neg hv]
    rw [rp_v_last_bump_child hC hG hi h1 h2 hch hjb hR hk]
    have hkM := (mem_children (show k ∈ children M j by rw [hk]; simp)).2
    exact (rpArg_o hC hkM).symm

theorem colPath_value {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {c d : ColCall} (h : ColPath M c d) : colCallValue ρ c = colCallValue ρ d := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (colStep_value hC hG hs)

/-- The last column's stopping flag is exactly its type test. -/
theorem colLast_value {M : Mat} {ρ : Valn} (S : SInv M) (hC : Cons M ρ) (hG : Good3 M ρ)
    {x : Nat} (hx : x + 1 = M.length) :
    colCallValue ρ (false, x) = decide (lastTy M ≠ 1) := by
  have hi : x < M.length := by omega
  have hlast : M.length - 1 = x := by omega
  by_cases h1 : entry M 1 x = 0
  · have h2 := S.r12 x h1
    have hv := (rp_v_row1_zero hC hi h1).1
    simp [colCallValue, hv, lastTy, hlast, h1, h2]
  · by_cases h2 : entry M 2 x = 0
    · have hs := (rp_last_type1 hC hG hx h1 h2).2.1
      have hv : ρ.v x ≠ z := by intro hv; rw [hv] at hs; contradiction
      simp [colCallValue, hv, rpSucc_of_isSucc hs, lastTy, hlast, h1, h2]
    · have hv := bump_v_ne_zero hC hG hi h1 h2
      simp [colCallValue, hv, rp_last_type2 hC hG hx h1 h2, lastTy, hlast, Nat.pos_of_ne_zero h2]

/-- Stopping at the parent of a final leaf bump is the type-2 stop. -/
theorem colBumpLast_value {M : Mat} {ρ : Valn} (S : SInv M) (hC : Cons M ρ) (hG : Good3 M ρ)
    {p x : Nat} (hx : x + 1 = M.length) (hp : x ∈ children M p) (hb : col M x = bump M p)
    (hc : children M x = []) : colCallValue ρ (false, p) = decide (lastTy M ≠ 1) := by
  have h2 : entry M 2 p = 1 := S.bumpE2 p x hp hb
  have h1 : entry M 1 p ≠ 0 := by intro h; have := S.r12 p h; omega
  have hpM : p < M.length := by have := mem_children hp; omega
  have hch := children_split_x hx hp
  have hrp := rp_v_last_bump_leaf hC hG hpM h1 (by omega) (R := []) hch hb (by simp) hc
  have hv := bump_v_ne_zero hC hG hpM h1 (by omega)
  have hx2 : entry M 2 x = 1 := by rw [e2_of_col hb]
  simp [colCallValue, hv, hrp, lastTy, show M.length - 1 = x by omega, hx2]

/-- Assembly of a subtree's structural path and its value steps. -/
theorem colReach_value {M : Mat} {ρ : Valn} (S : SInv M) (hC : Cons M ρ) (hG : Good3 M ρ)
    {i x : Nat} (hx : x + 1 = M.length) (h : ColReach M i x) :
    rpArg (ρ.o i) = decide (lastTy M ≠ 1) := by
  rcases h with hp | ⟨p, hp, hm, hb, hc⟩
  · exact (colPath_value hC hG hp).trans (colLast_value S hC hG hx)
  · exact (colPath_value hC hG hp).trans (colBumpLast_value S hC hG hx hm hb hc)

/-- No root ordering premise is needed to keep the final root's path. -/
theorem rpArg_root_last {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {R : Nat} (hR : R < M.length) (h0 : col M R = (0, 0, 0))
    (hlast : ∀ j, R < j → j < M.length → col M j ≠ (0, 0, 0)) :
    rpArg (root M ρ) = rpArg (ρ.o R) := by
  let f : Nat → T := fun i => if col M i = (0, 0, 0) then ρ.o i else z
  have hot : ∀ m, m ≤ M.length → ∀ t ∈ (List.range m).map f, isOT t = true := by
    intro m hm t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    have hiM : i < M.length := by have := List.mem_range.mp hi; omega
    dsimp [f]
    split
    · exact hG.ot_o i hiM
    · rfl
  have hn : ρ.o R ≠ z := single_ne_z (single_o hC hG hR)
  have key : ∀ m, R + 1 ≤ m → m ≤ M.length →
      rpArg (sumN ((List.range m).map f)) = rpArg (ρ.o R) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro hm
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hf : f R = ρ.o R := if_pos h0
      rw [hf, rpArg_sumN_snoc (hot R (by omega)) (hG.ot_o R hR) hn]
    | succ m hm ih =>
      intro hmM
      rw [List.range_succ, List.map_append, List.map_singleton, sumN_snoc]
      have hf : f m = z := if_neg (hlast m (by omega) (by omega))
      rw [hf, add_z_right, sf_ot (isOT_sumN _ (hot m (by omega)))]
      exact ih (by omega)
  exact key M.length (by omega) le_rfl

/-- The value-side assembly is complete once the last root's structural path is supplied. -/
theorem rpType_of_colReach (hGood : WfCofH2.HGood3) (hReach : HColReach) : RPType := by
  intro M hM hS hne hz t hv
  obtain ⟨ρ, rk, hC, hRk, ht⟩ := hv
  have hG := hGood M ρ rk hM hS hne hC hRk
  have S := sInv_std hM hS
  obtain ⟨R, hA, h0, hl⟩ := root_t1 S.r01 S.r12 S.e00 (M.length - 1)
  have hlen : 0 < M.length := List.length_pos_of_ne_nil hne
  have hRM : R < M.length := by have := hA.le; omega
  have hpath := hReach M hM hS hne hz R hA h0
  have hvpath := colReach_value S hC hG (by omega : M.length - 1 + 1 = M.length) hpath
  have hroot := rpArg_root_last hC hG hRM h0 (by
    intro j hRj hj hzero
    exact hl j hRj (by omega) (e0_of_col hzero))
  have hns : isSucc t = false := by
    apply Bool.eq_false_iff.mpr
    intro hs
    exact WfCofH1.hNotSucc M hM hS hne hz t ⟨ρ, rk, hC, hRk, ht⟩ (cof_of_isSucc hs)
  rw [ht, rpArg, hns] at hroot
  have he : rpSucc t = decide (lastTy M ≠ 1) := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using hroot.trans hvpath
  rw [he, decide_eq_true_eq]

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

/-- Conditional top: only the value-free structural reach remains to discharge RPType. -/
theorem translation_surj_res31_of_colReach
    (hG : WfCofH2.HGood3) (hReach : HColReach)
    (hE : WfCofH3.HEngPath) (hRS : WfCofH3.HRootSP)
    (hDL : WfCofC2.HDiagLoc) (hDS : WfCofC2.HDiagStep)
    (hG0 : WfCofC5.HCntAtG0) (hSt : WfCofC5.HCntStep0)
    (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res30L hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    hG (hDiagT1_of_RP (rpType_of_colReach hG hReach)) hE hRS hDL hDS hG0 hSt (hNoSucc1_of_RP (rpType_of_colReach hG hReach)) hC hot hvN hlt


end

#print axioms rpSucc_of_isSucc
#print axioms rpArg_psi_zero
#print axioms rpArg_o
#print axioms bump_v_ne_zero
#print axioms colStep_value
#print axioms colPath_value
#print axioms colLast_value
#print axioms colBumpLast_value
#print axioms colReach_value
#print axioms rpArg_root_last
#print axioms rpType_of_colReach
#print axioms translation_surj_res31_of_colReach

end Ytosk.V3Main.SeedPF
