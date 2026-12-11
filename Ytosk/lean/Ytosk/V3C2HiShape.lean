/-
**The field `hiSame` of the C2 path from a shape fact** (2026-12-11).

At a counted link `a → b` of the path from `c₀` down to `q − 1` (`ChainPathC10`), the field `hiSame` asks, when the
argument of `o(b)` ends with a high summand and `b` has earlier counted siblings (`d` the last of them),
`v(d) = v(b)` and `ψ_{v(a)}(0) < o(d)`.  On the C2 sets (2,018 instances, `probe_hiwhy.py` of `c2-chain-path`)
`d` has the column of `b`, `b` upgrades to its parent `a`, and `d` has counted children.  These three shape facts
give the field:
* `upg(b) = a < b` and `col(d) = col(b)` give `upg(d) = a` (`upg_eq_of_sib_col`);
* so `v(d) = v(a) = v(b)` (`v_upg_eq`, row 2 of `b` and `d` is `0` by `upg_e12` and `Z2`);
* `CL(d) ≠ []` gives `arg(d) ≠ 0` (`argT_ne_zero_iff`), so `ψ_{v(a)}(0) < ψ_{v(a)}(arg(d)) = o(d)`.
So the path with the shape field `hiShape` (`ChainPathC11`) gives `ChainPathC10`, and `C2ChainPathR16`
(`C2ChainPathR15` with `ChainPathC11`) gives `C2ChainPathR15`.  Top theorems `translation_order_res90`,
`translation_surj_res100`.
-/
import Ytosk.V3C1ArgZ9
import Ytosk.WfH7W2Sib

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfT2X G V3Main V3Main.SeedPF

/-- `CountSideR10` with the shape field `hiShape` in place of `hiSame`. -/
structure CountSideR11 (M N : Mat) (ρ σ : Valn) (s a0 : T) (k a b : Nat) (e : CountLink M N a b) : Prop where
  hiShape : b ≠ k → CL M b ≠ [] → ∀ pre' d, e.preM = pre' ++ [d] → ∀ P t, argT M ρ b = app P t → Single t →
    psi (succ (ρ.v b)) z z ≤ t →
      col M d = col M b ∧ upg M b = some a ∧ CL M d ≠ []

/-- **`hiSame` from `hiShape`.** -/
theorem CountSideR11.toR10 {M N : Mat} {ρ σ : Valn} {rk : Bool → Nat → Nat} {s a0 : T} {k a b : Nat}
    {e : CountLink M N a b} (C : StepCtx3 M ρ rk) (h : CountSideR11 M N ρ σ s a0 k a b e) :
    CountSideR10 M N ρ σ s a0 k a b e := by
  refine ⟨?_⟩
  intro hbk hcl pre' d hpre P t harg ht hhi
  obtain ⟨hcol, hu, hcld⟩ := h.hiShape hbk hcl pre' d hpre P t harg ht hhi
  have I := coreW C.S C.I
  have hCL : CL M a = pre' ++ [d] ++ [b] := by rw [e.clM, hpre]
  have hbCL : b ∈ CL M a := by rw [hCL]; simp
  have hdCL : d ∈ CL M a := by rw [hCL]; simp
  have hbch := cl_mem_children hbCL
  have hdch := cl_mem_children hdCL
  have hpb : par M 0 b = some a := (mem_children_iff.mp hbch).2
  have hpd : par M 0 d = some a := (mem_children_iff.mp hdch).2
  have hsorted : (CL M a).Pairwise (· < ·) := (children_sorted M a).filter _
  have hdb : d < b := by
    rw [hCL] at hsorted
    exact (List.pairwise_append.mp hsorted).2.2 d (by simp) b (by simp)
  have hab : a < b := (mem_children hbch).1
  have hud : upg M d = some a := WfH7W2.upg_eq_of_sib_col C.S hpd hpb hdb hcol hu hab
  have hbM : b < M.length := (mem_children hbch).2
  have hdM : d < M.length := (mem_children hdch).2
  have h12b := upg_e12 hu
  have h12d := upg_e12 hud
  have h2b : entry M 2 b = 0 := by have := C.S.z2 b; omega
  have h2d : entry M 2 d = 0 := by have := C.S.z2 d; omega
  have hvb : ρ.v b = ρ.v a := v_upg_eq I.cons hbM h12b.1 h2b hu (vOpt_ot I.good hbM)
    (fun _ _ _ j hj => I.good.ot_o j (mem_children hj).2)
  have hvd : ρ.v d = ρ.v a := v_upg_eq I.cons hdM h12d.1 h2d hud (vOpt_ot I.good hdM)
    (fun _ _ _ j hj => I.good.ot_o j (mem_children hj).2)
  refine ⟨hvd.trans hvb.symm, ?_⟩
  rw [hvd]
  have hne : argT M ρ d ≠ z := (argT_ne_zero_iff I.cons I.good hdM).mpr hcld
  have hz : z < argT M ρ d := by
    cases hX : argT M ρ d with
    | z => exact absurd hX hne
    | psi _ _ _ => exact T.z_lt_psi _ _ _
  exact (lt_iff_lt _ _).mp (psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, hz⟩))

/-- The counted path with the shape field `hiShape`. -/
inductive ChainPathC11 (M N : Mat) (ρ σ : Valn) (s a0 : T) (k : Nat) : Nat → Prop
  | base : ChainPathC11 M N ρ σ s a0 k k
  | counted {a b} (e : CountLink M N a b) : CountSideR11 M N ρ σ s a0 k a b e →
      ChainPathC11 M N ρ σ s a0 k b → ChainPathC11 M N ρ σ s a0 k a

theorem ChainPathC11.toC10 {M N : Mat} {ρ σ : Valn} {rk : Bool → Nat → Nat} {s a0 : T} {k a : Nat}
    (C : StepCtx3 M ρ rk) (hp : ChainPathC11 M N ρ σ s a0 k a) : ChainPathC10 M N ρ σ s a0 k a := by
  induction hp with
  | base => exact .base
  | counted e h _ ih => exact .counted e (h.toR10 C) ih

/-- **The leaf with the shape field:** `C2ChainPathR15` with `ChainPathC11`. -/
def C2ChainPathR16 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  (∃ pre c0, CL M r = pre ++ [c0] ∧ topped M c0 = true) ∨
  (∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      (ChainPathC11 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∨ BumpOne M c0 q) ∧
      RootHiSame M ρ pre c0)

theorem c2ChainPathR15_of_R16 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} {r L q : Nat}
    (C : StepCtx3 M ρ rk) (h : C2ChainPathR16 M ρ r L q) : C2ChainPathR15 M ρ r L q := by
  rcases h with htop | h
  · exact Or.inl htop
  · right
    intro n hn σ hCN hGN
    obtain ⟨pre, c0, hCL, hne, hp, hroot⟩ := h n hn σ hCN hGN
    exact ⟨pre, c0, hCL, hne, hp.imp (fun hp => hp.toC10 C) id, hroot⟩

theorem hC2PathR15_of_R16 (h : T2AtV3 (fun M ρ => C2At C2ChainPathR16 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2ChainPathR15 M ρ) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    c2ChainPathR15_of_R16 C (h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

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
    (hC2PathR16 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR16 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hChZ9 : T2AtV3 (fun M ρ => ACpF.C1ArgChZ9 M ρ))
    (hAbsC1 : T2AtV3 (fun M ρ => ACpF.C1AbsW M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR16 hInL hChZ9 hAbsC1 hLast2 hCopy hKG3

/-- **The top theorem with `C2ChainPathR16`** (2026-12-11): the C2 path field `hiSame` from the shape field
`hiShape` (`hC2PathR15_of_R16`). -/
theorem translation_order_res90
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res89 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 (AC2.hC2PathR15_of_R16 hC2PathR16) hInL
    hChZ9 hAbsC1 hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res100
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res99 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 (AC2.hC2PathR15_of_R16 hC2PathR16) hInL
    hChZ9 hAbsC1 hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.AC2.CountSideR11.toR10
#print axioms Ytosk.AC2.hC2PathR15_of_R16
#print axioms Ytosk.V3Main.SeedPF.translation_order_res90
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res100
