import Ytosk.V3TopFDLow
import Ytosk.V3DecPUntopA
import Ytosk.V3DecPSibM
import Ytosk.V3SibMerge
import Ytosk.V3AC2QCutB

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

def C1UntopShape (M : Mat) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] → topped (M.take (r + L)) c0 = false →
      q - 1 ∈ CL (M.take (r + L)) c0 ∧
      (∀ d ∈ children (M.take (r + L)) c0, d ≤ q - 1) ∧ upg M (q - 1) = some q

theorem c1LitU_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hSib3 : HSibColV3) (hSh : C1UntopShape M) : C1LitU M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ Lc c0 hCL htop u hlev hu g hg
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hx1 : M.length - 1 = r + L := by omega
  have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
  have hG := good3_take_anyV3U I (Ctx.drop (by omega)) (by omega) hτ'
  rw [hx1] at hG
  have hTlen : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hc0CL : c0 ∈ CL (M.take (r + L)) r := by rw [hCL]; simp
  have hc0T : c0 < (M.take (r + L)).length := (mem_children (cl_mem_children hc0CL)).2
  have hc0x : c0 < r + L := by rw [hTlen] at hc0T; exact hc0T
  obtain ⟨hkCL, hkmax, hupk⟩ := hSh r L hlen hr q hq hqr hncl hun Lc c0 hCL htop
  have hkT : q - 1 < (M.take (r + L)).length := (mem_children (cl_mem_children hkCL)).2
  have hux : ∀ c, upg M (r + L - 1) = some c → c = r + L := by
    intro c hc
    rw [hun] at hc
    cases hc
  have hvk : τ.v (q - 1) = qnS M ρ r L q := by
    rw [v_upg_takeG I hlen hτ hG hux hupk hqx]
    exact c_vqP_of_un hM hS I hlen hr hq hqr hun τ hτ
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hSW : SibColW M ρ := sibColW_of_U hX I.cons I.good
    (sibColU_of_3 hM hS I.cons I.rank I.good (hSib3 M ρ rk hM hS I.cons I.rank I.good))
  have hSibM := decPSibM_of_sibCol hM hS I hlen hr hq hqr hncl hSW
  have hR2 := decPUntopR2_of_sib hM hS I Ctx hlen hr hq hqr hncl hun hSibM
  have hR := decPUntopR_of_R2 hM hS I Ctx hlen hr hq hqr hncl hun hR2
  have hUT := decPUntop_of_R hM hS I Ctx hlen hr hq hqr hncl hun hR
  have hslt : qnS M ρ r L q < τ.v c0 := hUT τ hτ Lc c0 hCL htop
  have hqnu : ¬ qnS M ρ r L q < u := not_lt.mpr
    (le_trans (not_lt.mp hu) (le_of_lt (qnS_gt M ρ r L q)))
  have hsu : ¬ τ.v c0 < u := not_lt.mpr
    (le_trans (not_lt.mp hu) (le_trans (le_of_lt (qnS_gt M ρ r L q)) (le_of_lt hslt)))
  let y := argT (M.take (r + L)) τ c0
  have hoc0 : τ.o c0 = psi (τ.v c0) y z := o_cl_eq hτ hG hc0T
  have hock : τ.o (q - 1) = psi (qnS M ρ r L q) (argT (M.take (r + L)) τ (q - 1)) z := by
    rw [o_cl_eq hτ hG hkT]
    change psi (τ.v (q - 1)) (argT (M.take (r + L)) τ (q - 1)) z = _
    rw [hvk]
  obtain ⟨pre, hpre⟩ := c1_last_list ((children_sorted (M.take (r + L)) c0).filter _)
    hkCL (fun d hd => hkmax d (cl_mem_children hd))
  change CL (M.take (r + L)) c0 = pre ++ [q - 1] at hpre
  obtain ⟨hs, hp⟩ := cl_vals hτ hG hc0T
  have hmap : (CL (M.take (r + L)) c0).map τ.o = pre.map τ.o ++
      [psi (qnS M ρ r L q) (argT (M.take (r + L)) τ (q - 1)) z] := by
    rw [hpre, List.map_append]
    simp only [List.map_cons, List.map_nil, hock]
  rw [hmap] at hs hp
  have hnot : ¬ psi (τ.v c0) z z <
      psi (qnS M ρ r L q) (argT (M.take (r + L)) τ (q - 1)) z :=
    not_lt.mpr (le_of_lt (T.psi_lt_psi.mpr (Or.inl hslt)))
  have hy : y = add (spArg (τ.v c0) z (sumN (pre.map τ.o))) (τ.o (q - 1)) := by
    dsimp [y, argT]
    rw [hmap, spArg_snoc hs hp, step, if_neg (fun h => hnot h.2), hock]
  have hLow : (split y (psi (succ (τ.v c0)) z z)).2 ≠ z := by
    intro hz
    have hokmem : psi (qnS M ρ r L q) (argT (M.take (r + L)) τ (q - 1)) z ∈ summands y := by
      rw [hy, hock]
      obtain ⟨P, hP, _⟩ := add_eq_app_prefix (spArg (τ.v c0) z (sumN (pre.map τ.o)))
        (psi (qnS M ρ r L q) (argT (M.take (r + L)) τ (q - 1)) z)
      rw [hP, summands_app]
      simp [summands]
    have he := split_app (psi (succ (τ.v c0)) z z) y
    rw [hz, app_z_right] at he
    rw [← he] at hokmem
    exact split_fst_ge _ y _ hokmem (T.psi_lt_psi.mpr
      (Or.inl (lt_trans hslt (lt_succ_self _))))
  change g ∈ comps u (add (ρ.v r)
    (omega (sumN (one :: ((children M q).filter (fun d => decide (d < r + L))).map (bumpTerm M ρ q))))) at hg
  rcases comps_add _ _ _ _ hg with hgV | hgW
  · exact Or.inl hgV
  right
  have hgk : g ∈ comps u (τ.v (q - 1)) := by
    rw [hvk]
    exact c1_comps_add_right u hgW (ρ.v r)
  have hgok : g ∈ comps u (τ.o (q - 1)) := by
    rw [hock]
    apply comps_psi_mem_of hqnu
    right; right; left
    rwa [hvk] at hgk
  have hgy : g ∈ comps u y := by
    rw [hy]
    exact c1_comps_add_right u hgok _
  have hgoc0 : g ∈ comps u (τ.o c0) := by
    rw [hoc0]
    exact comps_psi_mem_of hsu (Or.inr (Or.inl hgy))
  obtain ⟨hsr, hpr⟩ := cl_vals hτ hG (by rw [hTlen]; exact hrx)
  have hmapr : (CL (M.take (r + L)) r).map τ.o = Lc.map τ.o ++ [psi (τ.v c0) y z] := by
    rw [hCL, List.map_append]
    simp only [List.map_cons, List.map_nil, hoc0]
  rw [hmapr] at hsr hpr
  have hX : t2X1 M r L τ = step (τ.v r) (spArg (τ.v r) z (sumN (Lc.map τ.o))) (τ.v c0) y z := by
    unfold t2X1
    rw [hmapr, spArg_snoc hsr hpr]
  rw [hX, step]
  split
  · have hot : isOT (psi (τ.v c0) y z) = true := by rw [← hoc0]; exact hG.ot_o c0 hc0T
    rw [H_eq hot, if_neg hLow, comps_app]
    rw [hoc0] at hgoc0
    exact List.mem_append_right _ hgoc0
  · rw [hoc0] at hgoc0
    exact c1_comps_add_right u hgoc0 _

theorem c1Lit_of2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hSib3 : HSibColV3) (hNK : C1TopNoKid M) (hSh : C1UntopShape M) : C1Lit M ρ :=
  c1Lit_of hM hS I Ctx hNK (c1LitU_of hM hS I Ctx hSib3 hSh)

end Ytosk.ACpF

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
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hNK : T2AtV3 (fun M _ => ACpF.C1TopNoKid M))
    (hSh : T2AtV3 (fun M _ => ACpF.C1UntopShape M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL hNK hSh hLev hLast2 hCopy hKG3


theorem translation_order_res41
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res40 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL hNK
    (fun M ρ rk C hz h2 => c1LitU_of C.std C.ne (coreW C.S C.I) C hSib3 (hSh M ρ rk C hz h2))
    hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res51
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res50 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL hNK
    (fun M ρ rk C hz h2 => c1LitU_of C.std C.ne (coreW C.S C.I) C hSib3 (hSh M ρ rk C hz h2))
    hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.c1LitU_of
#print axioms Ytosk.ACpF.c1Lit_of2
#print axioms Ytosk.V3Main.SeedPF.translation_order_res41
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res51
