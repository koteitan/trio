import Ytosk.V3C2RightEnd

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF

/-- A low last summand of a standard argument is below its enclosing psi term. -/
theorem low_last_lt_parent {sb y P t : T} (hot : isOT (psi sb y z) = true)
    (hy : y = app P t) (ht : Single t) (hlo : t < psi (succ sb) z z) :
    t < psi sb y z := by
  obtain ⟨_, w, x, rfl⟩ := ht
  have hws : w ≤ sb := lt_theta_iff.mp hlo
  rcases lt_or_eq_of_le hws with hws | rfl
  · exact psi_lt_psi.mpr (Or.inl hws)
  · have hx : x ∈ comps w y := by
      rw [hy, comps_app]
      exact List.mem_append_right _ (comps_psi_mem_of (lt_irrefl _) (Or.inl rfl))
    have hxy := comps_lt hot x hx
    exact psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, hxy⟩))

/-- If acc has no summand below t, it cannot enter the final t position of P+t. -/
theorem acc_le_prefix_of_last_bound {acc P t O : T}
    (hacc : ∀ q ∈ summands acc, O ≤ q) (ht : t ≤ O) (hlt : acc < app P t) : acc ≤ P := by
  rcases AQN.lt_app_cases P hlt with h | ⟨R, hR, hRt⟩
  · exact h
  · cases R with
    | z => rw [hR, app_z_right]
    | psi w x c =>
      have hmem : psi w x z ∈ summands acc := by
        rw [hR, summands_app]
        exact List.mem_append_right _ (by simp [summands])
      have hge := hacc _ hmem
      have hhead : psi w x z ≤ psi w x c := head_le_self (psi w x c)
      exact False.elim ((not_lt_of_ge (le_trans ht hge)) (lt_of_le_of_lt hhead hRt))

theorem acc_le_prefix_low {sb y acc P t : T} (hot : isOT (psi sb y z) = true)
    (hacc : ∀ q ∈ summands acc, psi sb y z ≤ q)
    (hy : y = app P t) (ht : Single t) (hlo : t < psi (succ sb) z z)
    (hlt : lt acc y = true) : acc ≤ P := by
  apply acc_le_prefix_of_last_bound hacc (le_of_lt (low_last_lt_parent hot hy ht hlo))
  rwa [← hy]

/-- Only the high last-summand case remains. -/
def AccLePHi (sb acc y y' : T) : Prop :=
  ∀ P t t', y = app P t → y' = app P t' → Single t → Single t' →
    psi (succ sb) z z ≤ t → lt acc y = true → acc ≤ P

theorem accLeP_of_hi {sb acc y y' : T} (hot : isOT (psi sb y z) = true)
    (hacc : ∀ q ∈ summands acc, psi sb y z ≤ q) (hHi : AccLePHi sb acc y y') :
    AccLeP acc y y' := by
  intro P t t' hy hy' ht ht' hlt
  by_cases hlo : t < psi (succ sb) z z
  · exact acc_le_prefix_low hot hacc hy ht hlo hlt
  · exact hHi P t t' hy hy' ht ht' (not_lt.mp hlo) hlt

structure CountSideR8 (M N : Mat) (ρ σ : Valn) (s a0 : T) (k a b : Nat) (e : CountLink M N a b) : Prop where
  tgt : b ≠ k → CL M b ≠ []
  accHi : b ≠ k → CL M b ≠ [] →
    AccLePHi (ρ.v b) (spArg (ρ.v a) z (sumN (e.preM.map ρ.o))) (argT M ρ b) (argT N σ b)

inductive ChainPathS8 (M N : Mat) (ρ σ : Valn) (s a0 : T) (k : Nat) : Nat → Prop
  | base : ChainPathS8 M N ρ σ s a0 k k
  | counted {a b} (e : CountLink M N a b) : CountSideR8 M N ρ σ s a0 k a b e →
      ChainPathS8 M N ρ σ s a0 k b → ChainPathS8 M N ρ σ s a0 k a
  | bump {a c} (e : BumpLink M N a c) : BumpSideR2 M N ρ σ s a c e →
      ChainPathS8 M N ρ σ s a0 k c → ChainPathS8 M N ρ σ s a0 k a

theorem ChainPathS8.toPath {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathS8 M N ρ σ s a0 k a) : ChainPath M N k a := by
  induction hp with
  | base => exact .base
  | counted e _ _ ih => exact .counted e ih
  | bump e _ _ ih => exact .bump e ih

theorem ChainPathS8.anc {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathS8 M N ρ σ s a0 k a) : Anc0 M a k := hp.toPath.anc

def C2ChainPathR8 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      ChainPathS8 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∧
      (CL M c0 ≠ [] → AccLePHi (ρ.v c0) (spArg (ρ.v r) z (sumN (pre.map ρ.o)))
        (argT M ρ c0) (argT (G2 M r L n) σ c0))

/-- Every counted edge already supplies the summand bound needed for the low case. -/
theorem chainPathS7_of_S8 {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hCM : Cons M ρ) (hGM : Good3 M ρ)
    (hp : ChainPathS8 M N ρ σ s a0 k a) : ChainPathS7 M N ρ σ s a0 k a := by
  induction hp with
  | base => exact .base
  | @counted a b e hside _ ih =>
    have hbCL : b ∈ CL M a := by rw [e.clM]; simp
    have hb := cl_mem_children hbCL
    have hbM := (mem_children hb).2
    have haM : a < M.length := by have := (mem_children hb).1; omega
    have ho : ρ.o b = psi (ρ.v b) (argT M ρ b) z := o_cl_eq hCM hGM hbM
    have hot : isOT (psi (ρ.v b) (argT M ρ b) z) = true := by rw [← ho]; exact hGM.ot_o b hbM
    have hacc := acc_ge_last hCM hGM haM e.clM
    rw [ho] at hacc
    exact .counted e ⟨hside.tgt, fun hbk hnil => accLeP_of_hi hot hacc (hside.accHi hbk hnil)⟩ ih
  | bump e hside _ ih => exact .bump e hside ih

theorem hC2PathR7_of_R8
    (h : T2AtV3 (fun M ρ => C2At C2ChainPathR8 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2ChainPathR7 M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN
  obtain ⟨pre, c0, hCL, hne, hp, hHi⟩ := h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN
  have I := coreW C.S C.I
  refine ⟨pre, c0, hCL, hne, chainPathS7_of_S8 I.cons I.good hp, ?_⟩
  intro hnil
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hc := cl_mem_children hcCL
  have hcM := (mem_children hc).2
  have hrM : r < M.length := by have := (mem_children hc).1; omega
  have ho : ρ.o c0 = psi (ρ.v c0) (argT M ρ c0) z := o_cl_eq I.cons I.good hcM
  have hot : isOT (psi (ρ.v c0) (argT M ρ c0) z) = true := by rw [← ho]; exact I.good.ot_o c0 hcM
  have hacc := acc_ge_last I.cons I.good hrM hCL
  rw [ho] at hacc
  exact accLeP_of_hi hot hacc (hHi hnil)

end Ytosk.AC2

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
    (hC2PathR8 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR8 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR8 hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res59
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res58 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR7_of_R8 hC2PathR8) hInL hP hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res69
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res68 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR7_of_R8 hC2PathR8) hInL hP hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF









#print axioms Ytosk.AC2.low_last_lt_parent
#print axioms Ytosk.AC2.acc_le_prefix_of_last_bound
#print axioms Ytosk.AC2.acc_le_prefix_low
#print axioms Ytosk.AC2.accLeP_of_hi
#print axioms Ytosk.AC2.chainPathS7_of_S8
#print axioms Ytosk.AC2.hC2PathR7_of_R8
#print axioms Ytosk.V3Main.SeedPF.translation_order_res59
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res69

namespace Ytosk.AC2
open T

/-- The high case needs matrix information beyond the term cut and the summand bound. -/
theorem high_last_obstacle :
    let s := one
    let a0 := succ one
    let sb := a0
    let y := psi (succ sb) (psi a0 z z) z
    let y' := psi (succ sb) (psi s z z) z
    let acc := psi sb y z
    isOT (psi sb y z) = true ∧ isOT (psi sb y' z) = true ∧
      CutE s a0 y y' ∧ RightEnd s sb y y' ∧
      (∀ q ∈ summands acc, psi sb y z ≤ q) ∧ ¬ AccLePHi sb acc y y' := by
  dsimp only
  refine ⟨by decide, by decide, CutE.arg (by decide) CutE.here, ?_, ?_, ?_⟩
  · refine ⟨z, _, _, rfl, rfl, ⟨by decide, _, _, rfl⟩, ⟨by decide, _, _, rfl⟩,
      by decide, Or.inl ⟨_, _, _, rfl, rfl⟩⟩
  · intro q hq
    simp only [summands, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact le_refl _
  · intro h
    have hh := h z _ _ rfl rfl ⟨by decide, _, _, rfl⟩ ⟨by decide, _, _, rfl⟩ (by decide) (by decide)
    exact (by decide : ¬ psi (succ one) (psi (succ (succ one)) (psi (succ one) z z) z) z ≤ z) hh

end Ytosk.AC2

#print axioms Ytosk.AC2.high_last_obstacle
