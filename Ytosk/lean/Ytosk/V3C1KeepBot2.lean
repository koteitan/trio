import Ytosk.V3C1KeepBot

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

def C1UntopPath2 (M : Mat) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] → topped (M.take (r + L)) c0 = false →
      Anc0 (M.take (r + L)) c0 (q - 1) ∧
      (∀ p a, Anc0 (M.take (r + L)) c0 p → a ∈ children (M.take (r + L)) p →
        Anc0 (M.take (r + L)) a (q - 1) → col (M.take (r + L)) a ≠ bump (M.take (r + L)) p →
        Counted (M.take (r + L)) p a) ∧
      (∀ a, Anc0 (M.take (r + L)) c0 a → Anc0 (M.take (r + L)) a (q - 1) → a ≠ c0 →
        par (M.take (r + L)) 1 a = some r → entry (M.take (r + L)) 2 a ≠ 1)

theorem c1UntopPath_of2 {M : Mat} (h : C1UntopPath2 M) : C1UntopPath M := by
  intro r L hlen hr q hq hqr hncl hun Lc c0 hCL htop
  obtain ⟨he, hc, _⟩ := h r L hlen hr q hq hqr hncl hun Lc c0 hCL htop
  exact ⟨he, hc⟩

private theorem anchor_le {N : Mat} {τ : Valn} (hC : Cons N τ) (hG : Good3 N τ)
    (hZ2 : Z2 N) (hR0 : R0P N) {r c k : Nat} (hk : k < N.length)
    (hpc : par N 0 c = some r) (hp1c : par N 1 c = some r) (hp1k : par N 1 k = some r)
    (hcol : col N c = (entry N 0 r + 1, entry N 1 k, entry N 2 r + 1))
    (hshape : ∀ a, Anc0 N c a → Anc0 N a k → a ≠ c → par N 1 a = some r → entry N 2 a ≠ 1) :
    ∀ a, Anc0 N c a → Anc0 N a k → a ≠ k → τ.v c ≤ τ.v a := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro hca hak hne
    by_cases hac : a = c
    · subst a; exact le_refl _
    have hrc := anc0_of_par N 0 r c hpc
    have hra := hrc.trans hca
    have hral : r < a := by have := par_lt N 0 c r hpc; have := hca.le; omega
    have hal : a < N.length := by have := hak.le; omega
    have he1 := par1_between hp1k a hak hral
    obtain ⟨m, hm, hrm, harm⟩ := par1_near hra (by omega) (by have := par1_entry_lt hp1k; omega)
    by_cases hmr : m = r
    · subst m
      have he1a : entry N 1 a = entry N 1 k := by
        have hc1 := e1_of_col hcol
        have hbet := par1_between hm c hca (par_lt N 0 c r hpc)
        omega
      have h2a : entry N 2 a = 0 := by have := hshape a hca hak hac hm; have := hZ2 a; omega
      have ha1 : entry N 1 a ≠ 0 := by have := par1_entry_lt hm; omega
      have hnext0 := hR0 (a + 1) a (child_succ hak hne)
      have hc0a := anc0_e0_lt hca (Ne.symm hac)
      have hup : upg N a = some c := upg_of_anc_target (by have := hak.le; omega) ha1 h2a hm hp1c
        (by rwa [he1a]) hca (Ne.symm hac) (by have := e0_of_col hcol; omega)
      rw [v_upg_eq hC hal ha1 h2a hup (vOpt_ot hG hal)
        (fun j _ _ d hd => hG.ot_o d (mem_children hd).2)]
    · have hma := anc0_of_par N 1 m a hm
      have hml := par_lt N 1 a m hm
      have hcm : c ≤ m := by
        by_contra hn
        have hmc := anc_between hma c (by omega) hca.le
        have := (anc0_par hmc (by omega) hpc).le
        omega
      have hcmA := anc_between hca m hcm hml.le
      exact le_trans (ih m hml hcmA (hma.trans hak) (by have := hak.le; omega))
        (v_par1_le hC hG hal (by have := par1_entry_lt hm; omega) hm)

theorem c1KeepBot_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hSib3 : HSibColV3) (hP2 : C1UntopPath2 M) : C1KeepBot M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ Lc c0 hCL htop p hcp hpc hkchild
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hkx : q - 1 < r + L := by omega
  have hTlen : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hkT : q - 1 < (M.take (r + L)).length := by rw [hTlen]; exact hkx
  have hx1 : M.length - 1 = r + L := by omega
  have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
  have hG := good3_take_anyV3U I (Ctx.drop (by omega)) (by omega) hτ'
  rw [hx1] at hG
  obtain ⟨hend, _, hshape⟩ := hP2 r L hlen hr q hq hqr hncl hun Lc c0 hCL htop
  have hcCL : c0 ∈ CL (M.take (r + L)) r := by rw [hCL]; simp
  have hcT := cl_mem_children hcCL
  have hcM : c0 ∈ children M r := by rw [children_take] at hcT; exact (List.mem_filter.mp hcT).1
  have hpc0 := (mem_children_iff.mp hcM).2
  have hcx : c0 < r + L := by have := (mem_children hcM).2; have := hend.le; omega
  obtain ⟨hpq, hnq, _⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
  have hcq : c0 < q := by have := hend.le; have := (mem_children hcM).1; omega
  have hup := c1_upg_pred hM hS I hlen hr hq hqr hncl
  obtain ⟨m, hp1k, hp1q, hcolq, _⟩ := upg_spec hup
  have hmr : m = r := by
    apply anc0_eq_of_e0 (anc0_of_par M 1 m q hp1q) (anc0_of_child hqM)
    have h0 := e0_of_col hcolq
    have h0r := I.r0p q r hpq
    omega
  subst m
  have hcAk : Anc0 M c0 (q - 1) := anc0_of_take hend
  have h1lo := (sInvXJ_std hM hS).1.r1s c0 r hpc0
  have h1hi := par1_between hp1k c0 hcAk (mem_children hcM).1
  have h1k := par1_entry_lt hp1k
  have h1c : entry M 1 c0 = entry M 1 (q - 1) := by omega
  have hp1c : par M 1 c0 = some r := par1_of_child hpc0 (by omega)
  have hlecol := AC2.sib_le_lt I.sd hcM hqM hcq
  have h0c := I.r0p c0 r hpc0
  have h0q := I.r0p q r hpq
  have h1q := e1_of_col hcolq
  have h2q := e2_of_col hcolq
  have h2r : entry M 2 r = 0 := (par2_facts I.z2 (by omega) hr).1
  have h2c : entry M 2 c0 = 1 := by
    change colLe (entry M 0 q, entry M 1 q, entry M 2 q)
      (entry M 0 c0, entry M 1 c0, entry M 2 c0) at hlecol
    unfold colLe at hlecol
    dsimp only at hlecol
    have := I.z2 c0
    omega
  have hcolc : col M c0 = (entry M 0 r + 1, entry M 1 (q - 1), entry M 2 r + 1) := by
    rw [entry_col M c0, h0c, h1c, h2c, h2r]
  have hp1cT : par (M.take (r + L)) 1 c0 = some r := by rw [par_take M 1 c0 hcx]; exact hp1c
  have hp1kT : par (M.take (r + L)) 1 (q - 1) = some r := by rw [par_take M 1 (q - 1) hkx]; exact hp1k
  have hcolcT : col (M.take (r + L)) c0 =
      (entry (M.take (r + L)) 0 r + 1, entry (M.take (r + L)) 1 (q - 1), entry (M.take (r + L)) 2 r + 1) := by
    rw [col_take M hcx, entry_take M 0 hrx, entry_take M 1 hkx, entry_take M 2 hrx]
    exact hcolc
  have hR0T := R0P_take I.r0p (r + L)
  have hZ2T := Z2_take I.z2 (r + L)
  have hbound : τ.v c0 ≤ τ.v p := anchor_le hτ hG hZ2T hR0T hkT
    (mem_children_iff.mp hcT).2 hp1cT hp1kT hcolcT hshape p hcp (anc0_of_child hkchild)
    (by have := (mem_children hkchild).1; omega)
  obtain ⟨hX, _⟩ := sInvXJ_std hM hS
  have hSW : SibColW M ρ := sibColW_of_U hX I.cons I.good
    (sibColU_of_3 hM hS I.cons I.rank I.good (hSib3 M ρ rk hM hS I.cons I.rank I.good))
  have hSibM := decPSibM_of_sibCol hM hS I hlen hr hq hqr hncl hSW
  have hR2 := decPUntopR2_of_sib hM hS I Ctx hlen hr hq hqr hncl hun hSibM
  have hR := decPUntopR_of_R2 hM hS I Ctx hlen hr hq hqr hncl hun hR2
  exact lt_of_lt_of_le (decPUntop_of_R hM hS I Ctx hlen hr hq hqr hncl hun hR τ hτ Lc c0 hCL htop) hbound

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
    (hP2 : T2AtV3 (fun M _ => ACpF.C1UntopPath2 M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL hP2 hLev hLast2 hCopy hKG3

theorem translation_order_res46
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res45 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL
    (fun M ρ rk C hz h2 => c1UntopPath_of2 (hP2 M ρ rk C hz h2))
    (fun M ρ rk C hz h2 => c1KeepBot_of C.std C.ne (coreW C.S C.I) C hSib3 (hP2 M ρ rk C hz h2))
    hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res56
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res55 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL
    (fun M ρ rk C hz h2 => c1UntopPath_of2 (hP2 M ρ rk C hz h2))
    (fun M ρ rk C hz h2 => c1KeepBot_of C.std C.ne (coreW C.S C.I) C hSib3 (hP2 M ρ rk C hz h2))
    hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.c1KeepBot_of
#print axioms Ytosk.V3Main.SeedPF.translation_order_res46
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res56
