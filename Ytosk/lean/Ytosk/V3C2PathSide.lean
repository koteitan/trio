import Ytosk.V3C2CountSide

/- Side conditions belong to the selected derivation. In particular, the middle
column of a bump jump does not create an additional counted-edge obligation. -/

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF

/-- Side conditions belong to the edges chosen by the derivation. -/
inductive ChainPathS (M N : Mat) (ρ σ : Valn) (s a0 : T) (k : Nat) : Nat → Prop
  | base : ChainPathS M N ρ σ s a0 k k
  | counted {a b} (e : CountLink M N a b) : CountSideR M N ρ σ s a0 a b e →
      ChainPathS M N ρ σ s a0 k b → ChainPathS M N ρ σ s a0 k a
  | bump {a c} (e : BumpLink M N a c) : BumpSideR M N ρ σ s a c e →
      ChainPathS M N ρ σ s a0 k c → ChainPathS M N ρ σ s a0 k a

theorem ChainPathS.toPath {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathS M N ρ σ s a0 k a) : ChainPath M N k a := by
  induction hp with
  | base => exact .base
  | counted e _ _ ih => exact .counted e ih
  | bump e _ _ ih => exact .bump e ih

theorem ChainPathS.anc {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathS M N ρ σ s a0 k a) : Anc0 M a k := hp.toPath.anc

theorem ChainPathS.cut {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn}
    (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    (hXM : SInvX M) (hXN : SInvX (G2 M r L n))
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    {s a0 : T} (hs : z < s) (hsa : s ≤ a0) {a : Nat}
    (hp : ChainPathS M (G2 M r L n) ρ σ s a0 (q - 1) a) (ha : Anc0 M c0 a)
    (hbase : CutA s a0 (ρ.o (q - 1)) (σ.o (q - 1))) :
    CutA s a0 (ρ.o a) (σ.o a) ∧ (a ≠ q - 1 → CutAN s a0 (ρ.o a) (σ.o a)) := by
  have I := coreW C.S C.I
  induction hp with
  | base => exact ⟨hbase, fun hn => False.elim (hn rfl)⟩
  | @counted a b e hside hp ih =>
    have hbCL : b ∈ CL M a := by rw [e.clM]; simp
    have hab := anc0_of_child (cl_mem_children hbCL)
    have hbcut := (ih (ha.trans hab)).1
    have hfull : CountSide M (G2 M r L n) ρ σ s a0 a b e :=
      ⟨count_v_same C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL ha hp.anc e,
       hside.level, hside.earlier, hside.step⟩
    have hcut := counted_link_cut I.cons I.good hCN hGN hsa e hfull hbcut
    exact ⟨hcut.1, fun _ => hcut.2⟩
  | @bump a c e hside hp ih =>
    have hac := (anc0_of_child e.childM).trans (anc0_of_child e.kidM)
    have hccut := (ih (ha.trans hac)).1
    have hfull : BumpSide M (G2 M r L n) ρ σ s a c e :=
      ⟨chain_base_same C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL ha (hac.trans hp.anc),
       hside.grandSum, hside.grandOmega, hside.bumpSum, hside.bumpOmega, hside.parentAdd⟩
    have hcut := bump_link_cut hXM hXN I.cons I.good hCN hGN hs hsa e hfull hccut
    exact ⟨hcut.1, fun _ => hcut.2⟩

/-- One chosen path and its local side conditions, together with the root step. -/
def C2ChainPathR (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      ChainPathS M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∧
      RootStepSide (qnS M ρ r L q) (ρ.v q) (ρ.v r) (spArg (ρ.v r) z (sumN (pre.map ρ.o)))
        (ρ.v c0) (argT M ρ c0) (σ.v c0) (argT (G2 M r L n) σ c0)

theorem c2QCutB_of_pathR {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {k : Nat} (hu : upg M (r + L - 1) = some k) (hpathR : C2ChainPathR M ρ r L q) : C2QCutB M ρ r L q := by
  intro n hn σ hCN hGN
  have I := coreW C.S C.I
  obtain ⟨hXM, hJM⟩ := sInvXJ_std C.std C.ne
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  obtain ⟨hpq, _, _⟩ := c_q_facts C.std C.ne I hlen hr hq hqr hncl
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hL2 : 2 ≤ L := by omega
  have hx : M.length - 1 = r + L := by omega
  have hxM : r + L < M.length := by omega
  have h2x : 0 < entry M 2 (r + L) := by
    obtain ⟨_, _, _, he, _, _⟩ := (par2_iff M hxM).mp hr
    have he' : entry M 2 r < entry M 2 (r + L) := he
    omega
  have hz : col M (M.length - 1) ≠ (0, 0, 0) := by
    intro he
    have h := e2_of_col he
    rw [hx] at h
    omega
  have h2 : TRIO.srow M (M.length - 1) = 2 := by
    unfold TRIO.srow
    rw [hx]
    simp only [show 0 < TRIO.entry M 2 (r + L) from h2x, if_true]
  have hexp : expand M n = G2 M r L n := by
    have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
    have he := expand_eq_gexp M n (by omega) hzT (by rw [h2, hx]; exact hr)
    rw [h2, hx] at he
    simpa only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] using he
  have hNstd : Std (G2 M r L n) := by rw [← hexp]; exact Std.exp n C.std
  have hlenN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hprod := Nat.mul_le_mul_right L hn
  have hMN : M.length ≤ (G2 M r L n).length := by rw [hlenN]; omega
  have hNne : G2 M r L n ≠ SRO := by
    rw [← hexp]
    exact expand_ne_SRO C.std n
  have hXN := (sInvXJ_std hNstd hNne).1
  have hqm : q - 1 + 1 = q := by omega
  have hbaseM : upg M (q - 1) = some (q - 1 + 1) := by
    rw [hqm]
    exact ACpF.c1_upg_pred C.std C.ne I hlen hr hq hqr hncl
  have hbaseN : upg (G2 M r L n) (q - 1) = some (q - 1 + 1) := by
    rw [← upg_take (G2 M r L n) (show q - 1 + 1 < r + L by omega),
      gexp_take_x hlen (show 1 ≤ n by omega), upg_take M (show q - 1 + 1 < r + L by omega)]
    exact hbaseM
  have hvq := vq_eq_gexp C.std C.ne I hz h2 hlen hr hn hCN hq hqr
  have hbase : CutA (qnS M ρ r L q) (ρ.v q) (ρ.o (q - 1)) (σ.o (q - 1)) := by
    have h := chain_base I.r0p I.z2 I.cons I.good hXN.r0p hXN.z2 hCN hGN
      (c := q - 1) (by omega) (by omega) hbaseM hbaseN (s := qnS M ρ r L q) (by rwa [hqm])
    simpa only [hqm] using h
  have hs : z < qnS M ρ r L q := lt_of_le_of_lt (z_le (ρ.v r)) (qnS_gt M ρ r L q)
  have hsa : qnS M ρ r L q ≤ ρ.v q := le_of_lt (qn_vqlt C.std C.ne I hlen hr hq hqr)
  obtain ⟨pre, c0, hCL, hne, hpath, hstep⟩ := hpathR n hn σ hCN hGN
  have hroot := rootSide_of_step C hz h2 hlen hr hq hqr hncl hu hn hCN hGN hCL hstep
  have hc0 := (hpath.cut C hz h2 hlen hr hq hqr hncl hn hCN hGN hXM hXN hCL hs hsa (Anc0.refl _) hbase).2 hne
  exact root_cut I.cons I.good hCN hGN hMN hsa hCL hroot hc0

theorem hCutB_of_pathR
    (h : T2AtV3 (fun M ρ => C2At C2ChainPathR M ρ)) :
    T2AtV3 (fun M ρ => C2At C2QCutB M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu
  exact c2QCutB_of_pathR C hlen hr hq hqr hncl hu
    (h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

end Ytosk.AC2

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G ACpF

/-- The two seed frames follow directly from the cut proved along the chosen path. -/
theorem hVF21_of_pathR (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib3 : HSibColV3)
    (hC2PathR : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR M ρ)) :
    T2AtV3 (fun M ρ => SeedVFResV3R22Q M ρ) := fun M ρ rk C hz h2 =>
  ⟨AC2.hC2r_QPF_of_below_cutB hBXU2 hSib3 (AC2.hCutB_of_pathR hC2PathR) M ρ rk C hz h2,
   AC2.hC2r_QVF_of_below_cutB hBXU2 hSib3 (AC2.hCutB_of_pathR hC2PathR) M ρ rk C hz h2⟩

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hC2PathR : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res52
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res47 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (hVF21_of_pathR hBXU2 hSib3 hC2PathR)
    (AC2.hC2R4_of_cutB (AC2.hCutB_of_pathR hC2PathR)) hInL hP
    hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res62
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res57 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (hVF21_of_pathR hBXU2 hSib3 hC2PathR)
    (AC2.hC2R4_of_cutB (AC2.hCutB_of_pathR hC2PathR)) hInL hP
    hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF


#print axioms Ytosk.AC2.ChainPathS.cut
#print axioms Ytosk.AC2.c2QCutB_of_pathR
#print axioms Ytosk.AC2.hCutB_of_pathR
#print axioms Ytosk.V3Main.SeedPF.translation_order_res52
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res62
