import Ytosk.V3C1Keep

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

def C1KeepBot (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ →
    ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] → topped (M.take (r + L)) c0 = false →
      ∀ p, Anc0 (M.take (r + L)) c0 p → p ≠ c0 → q - 1 ∈ children (M.take (r + L)) p →
        qnS M ρ r L q < τ.v p


theorem c1Keep_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hSib3 : HSibColV3) (hP : C1UntopPath M) (hBot : C1KeepBot M ρ) : C1Keep M := by
  intro r L hlen hr q hq hqr hncl hun τ hτ Lc c0 hCL htop p a hcp ha hak hnotb hcase
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hkx : q - 1 < r + L := by omega
  have hx1 : M.length - 1 = r + L := by omega
  have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
  have hG := good3_take_anyV3U I (Ctx.drop (by omega)) (by omega) hτ'
  rw [hx1] at hG
  have hTlen : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hkT : q - 1 < (M.take (r + L)).length := by rw [hTlen]; exact hkx
  obtain ⟨hEnd, hCountPath⟩ := hP r L hlen hr q hq hqr hncl hun Lc c0 hCL htop
  have hcCL : c0 ∈ CL (M.take (r + L)) r := by rw [hCL]; simp
  have hcT := cl_mem_children hcCL
  obtain ⟨hpq, hnqT, _⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqT : q ∈ children (M.take (r + L)) r := by
    rw [children_take]
    exact List.mem_filter.mpr ⟨mem_children_iff.mpr ⟨by omega, hpq⟩, by simpa using hqx⟩
  have hcq : c0 ≠ q := by
    intro he
    subst c0
    exact hnqT (by simpa [CL] using (List.mem_filter.mp hcCL).2)
  have he0 : EndAt (M.take (r + L)) c0 (q - 1) := by
    refine ⟨hEnd.le, fun t hct htk => anc_between hEnd t hct htk, ?_⟩
    rw [show q - 1 + 1 = q by have := (mem_children hqT).1; omega]
    exact not_anc_sib hcT hqT hcq
  have hpk : Anc0 (M.take (r + L)) p (q - 1) := (anc0_of_child ha).trans hak
  have hpEnd : EndAt (M.take (r + L)) p (q - 1) := by
    refine ⟨hpk.le, fun t hpt htk => anc_between hpk t hpt htk, ?_⟩
    intro h
    exact he0.2.2 (hcp.trans h)
  have hmax : ∀ d ∈ children (M.take (r + L)) p, d ≤ a := by
    intro d hd
    by_contra hn
    have hdk := c1_desc_le_end hpEnd (anc0_of_child hd)
    exact not_anc_sib ha hd (by omega) (anc_between hak d (by omega) hdk)
  have hCount := hCountPath p a hcp ha hak hnotb
  have haCL : a ∈ CL (M.take (r + L)) p := List.mem_filter.mpr ⟨ha, by simpa using hCount⟩
  obtain ⟨pre, hpre⟩ := c1_last_list ((children_sorted (M.take (r + L)) p).filter _)
    haCL (fun d hd => hmax d (cl_mem_children hd))
  change CL (M.take (r + L)) p = pre ++ [a] at hpre
  rcases hcase with heq | hbump
  · subst a
    have hup := c1_upg_pred hM hS I hlen hr hq hqr hncl
    have hslt : qnS M ρ r L q < τ.v p := by
      by_cases he : p = c0
      · subst p
        obtain ⟨hX, _⟩ := sInvXJ_std hM hS
        have hSW : SibColW M ρ := sibColW_of_U hX I.cons I.good
          (sibColU_of_3 hM hS I.cons I.rank I.good (hSib3 M ρ rk hM hS I.cons I.rank I.good))
        have hSibM := decPSibM_of_sibCol hM hS I hlen hr hq hqr hncl hSW
        have hR2 := decPUntopR2_of_sib hM hS I Ctx hlen hr hq hqr hncl hun hSibM
        have hR := decPUntopR_of_R2 hM hS I Ctx hlen hr hq hqr hncl hun hR2
        exact decPUntop_of_R hM hS I Ctx hlen hr hq hqr hncl hun hR τ hτ Lc c0 hCL htop
      · exact hBot r L hlen hr q hq hqr hncl hun τ hτ Lc c0 hCL htop p hcp he ha
    have hux : ∀ d, upg M (r + L - 1) = some d → d = r + L := by
      intro d hd
      rw [hun] at hd
      cases hd
    have hvk : τ.v (q - 1) = qnS M ρ r L q := by
      rw [v_upg_takeG I hlen hτ hG hux hup hqx]
      exact c_vqP_of_un hM hS I hlen hr hq hqr hun τ hτ
    have hock : τ.o (q - 1) = psi (τ.v (q - 1)) (argT (M.take (r + L)) τ (q - 1)) z := o_cl_eq hτ hG hkT
    have hnot : ¬ psi (τ.v p) z z <
        psi (τ.v (q - 1)) (argT (M.take (r + L)) τ (q - 1)) z := by
      apply not_lt.mpr
      apply le_of_lt
      apply T.psi_lt_psi.mpr
      left
      rwa [hvk]
    rw [c1_arg_last_step hτ hG hpre, step, if_neg (fun h => hnot h.2)]
    obtain ⟨P, hP, _⟩ := add_eq_app_prefix (spArg (τ.v p) z (sumN (pre.map τ.o)))
      (psi (τ.v (q - 1)) (argT (M.take (r + L)) τ (q - 1)) z)
    rw [hP, summands_app, hock]
    simp [summands]
  · obtain ⟨b, hb, hbl, hbb⟩ := hbump
    obtain ⟨preB, hpreB⟩ := c1_last_list (children_sorted (M.take (r + L)) a) hb hbl
    have hatop : topped (M.take (r + L)) a = true := by
      have hget : (children (M.take (r + L)) a).getLast? = some b := by
        rw [hpreB, List.getLast?_append]
        simp
      unfold topped
      rw [hget]
      simpa using hbb
    have haT : a < (M.take (r + L)).length := (mem_children ha).2
    have hax : a < r + L := by rw [hTlen] at haT; exact haT
    have hNo := cl_nil_of_topped I.r0p I.z2 I.sd I.z1 I.be (by omega) hax hatop
    have harg0 : argT (M.take (r + L)) τ a = z := by
      simp [argT, hNo, spArg, sumN]
    have hoa : τ.o a = psi (τ.v a) z z := by
      rw [o_cl_eq hτ hG haT, hNo]
      rfl
    rw [c1_arg_last_step hτ hG hpre, harg0, step, if_neg (fun h => T.not_lt_z _ h.1)]
    obtain ⟨P, hacc, _⟩ := add_eq_app_prefix (spArg (τ.v p) z (sumN (pre.map τ.o))) (psi (τ.v a) z z)
    rw [hacc, summands_app, hoa]
    simp [summands]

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
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hBot : T2AtV3 (fun M ρ => ACpF.C1KeepBot M ρ))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL hP hBot hLev hLast2 hCopy hKG3

theorem translation_order_res45
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res44 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL hP
    (fun M ρ rk C hz h2 => c1Keep_of C.std C.ne (coreW C.S C.I) C hSib3
      (hP M ρ rk C hz h2) (hBot M ρ rk C hz h2))
    hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res55
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res54 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL hP
    (fun M ρ rk C hz h2 => c1Keep_of C.std C.ne (coreW C.S C.I) C hSib3
      (hP M ρ rk C hz h2) (hBot M ρ rk C hz h2))
    hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.c1Keep_of
#print axioms Ytosk.V3Main.SeedPF.translation_order_res45
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res55
