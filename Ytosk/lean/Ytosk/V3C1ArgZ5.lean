/-
**The C1 chain without the level field at the first frame** (2026-12-11).

In case C1 every child of `r` up to `q` has the column of `q` (`c1_child_col`) and the row-0 parent `r`, so it has the
row-1 parent of `q`, which is `r` (`c1_par1_q`, from `c1_qm1` and `upg_spec`).  Every child of `r` is at most `q`
(`c1_child_le_q`: the columns after `q` lie in the subtree of `q`).  So at the first frame `(r, c₀)` of the chain,
`P_1(c₀) = r` and the level field of `nn` holds; the leaf `C1ArgChZ5` asks the chain only from `c₀` on, after a
rewriting first frame, together with the field `B < arg_T(c₀)` of that frame.  Top theorems
`translation_order_res85`, `translation_surj_res95`.
-/
import Ytosk.V3C1ArgZ4

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- **In case C1, `P_1(q) = r`.** `q − 1` upgrades to `q` with `P_1(q − 1) = r` (`c1_qm1`), and an upgrade keeps
the row-1 parent (`upg_spec`). -/
theorem c1_par1_q {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS0 : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) :
    par M 1 q = some r := by
  obtain ⟨hu, hp1, -⟩ := c1_qm1 hM hS0 I hlen hr hq hqr hncl
  obtain ⟨m, hm1n, hm1q, -, -⟩ := upg_spec hu
  rw [hm1q]
  exact hm1n.symm.trans hp1

/-- **Every child of `r` is at most `q`**: a column after `q` lies in the subtree of `q`, which reaches the last
column `x`. -/
theorem c1_child_le_q {M : Mat} (hX : SInvX M) {r L q d : Nat} (hlen : r + L + 1 = M.length)
    (hq : par M 0 (r + L) = some q) (hpq0 : par M 0 q = some r) (hd : d ∈ children M r) : d ≤ q := by
  have hpd := (mem_children_iff.mp hd).2
  have hdl := (mem_children_iff.mp hd).1
  by_contra h
  have hlt : q < d := by omega
  have hAqx : Anc0 M q (r + L) := Anc0.step hq (Anc0.refl q)
  have hi := anc0_interval hAqx d hlt (by omega)
  have h1 := hX.r0p d r hpd
  have h2 := hX.r0p q r hpq0
  omega

/-- **In case C1 every child of `r` has the row-1 parent `r`**: it has the column of `q` (`c1_child_col`) and the
row-0 parent of `q`, so the search for the row-1 parent runs as for `q` (`par1_find`). -/
theorem c1_par1_child {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS0 : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) :
    ∀ d ∈ children M r, par M 1 d = some r := by
  intro d hd
  have hX := (sInvXJ_std hM hS0).1
  have hpq0 : par M 0 q = some r := par0_q_t2 hM hS0 I hlen hr hq hqr
  have hdq := c1_child_le_q hX hlen hq hpq0 hd
  have hcol := c1_child_col hM hS0 I hlen hr hq hqr hncl d hd hdq
  have he1 : entry M 1 d = entry M 1 q := by
    show (col M d).2.1 = (col M q).2.1
    rw [hcol]
  have hpd : par M 0 d = some r := (mem_children_iff.mp hd).2
  have h1 := par1_find M q
  have h2 := par1_find M d
  rw [ancL_eq hpq0] at h1
  rw [ancL_eq hpd, he1, ← h1] at h2
  rw [h2]
  exact c1_par1_q hM hS0 I hlen hr hq hqr hncl

/-- **Residual (t2, C1):** the chain `ArgChZ4` from `c₀`, after a first frame `(r, c₀)` that rewrites in `M`, with
the field `B < arg_T(c₀)` of that frame. -/
def C1ArgChZ5 (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ∀ pre b, CL M r = pre ++ [b] →
      ChTrig (ρ.v r) (spArg (ρ.v r) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (pre ≠ [] → (∀ g ∈ summands (argT (M.take (r + L)) τ b), ¬ g < psi (succ (ρ.v b)) z z) →
        (∀ g ∈ summands (argT M ρ b), ¬ g < psi (succ (ρ.v b)) z z) →
        lt (spArg (ρ.v r) z (sumN (pre.map ρ.o))) (argT (M.take (r + L)) τ b) = true) ∧
      ArgChZ4 (M.take (r + L)) M τ ρ r b

/-- **`C1ArgChZ4` from `C1ArgChZ5`**: at a first frame that does not rewrite, `P_1(c₀) = r` (`c1_par1_child`). -/
theorem c1ArgChZ4_of_Z5 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (h : C1ArgChZ5 M ρ) : C1ArgChZ4 M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ
  by_cases hnil : CL M r = []
  · exact ArgChZ4.nil hnil
  obtain ⟨pre, b, hcl⟩ : ∃ pre b, CL M r = pre ++ [b] :=
    ⟨(CL M r).dropLast, (CL M r).getLast hnil, (List.dropLast_append_getLast hnil).symm⟩
  by_cases ht : ChTrig (ρ.v r) (spArg (ρ.v r) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b)
  · obtain ⟨hB, hZ⟩ := h r L hlen hr q hq hqr hncl hun τ hτ pre b hcl ht
    exact ArgChZ4.tt hcl ht hB hZ
  · have I := coreW C.S C.I
    have hbch : b ∈ children M r := cl_mem_children (show b ∈ CL M r by rw [hcl]; simp)
    exact ArgChZ4.nn hcl ht (Or.inr (Or.inl (c1_par1_child C.std C.ne I hlen hr hq hqr hncl b hbch)))

/-- **`C1ArgChZ2` from `C1ArgChZ5` and `HSibColV3`.** -/
theorem c1ArgChZ2_of_Z5 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (hSib : HSibColV3)
    (h : C1ArgChZ5 M ρ) : C1ArgChZ2 M ρ :=
  c1ArgChZ2_of_Z4 C hSib (c1ArgChZ4_of_Z5 C h)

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
    (hC2PathR15 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR15 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hChZ5 : T2AtV3 (fun M ρ => ACpF.C1ArgChZ5 M ρ))
    (hAbsC1 : T2AtV3 (fun M ρ => ACpF.C1AbsW M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hChZ5 hAbsC1 hLast2 hCopy hKG3

/-- **The top theorem with `C1ArgChZ5`** (2026-12-11): `translation_order_res84` without the level field at the
first frame (`c1ArgChZ4_of_Z5`). -/
theorem translation_order_res85
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res83 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChZ2_of_Z5 C hSib3 (hChZ5 M ρ rk C hz h2))
    hAbsC1 hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res95
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res93 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChZ2_of_Z5 C hSib3 (hChZ5 M ρ rk C hz h2))
    hAbsC1 hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end

#print axioms translation_order_res85
#print axioms translation_surj_res95

end Ytosk.V3Main.SeedPF
