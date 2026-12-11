/-
**The level field of the C1 chain only at columns with row 2 equal to `0`** (2026-12-11).

A counted child `b` of `c` with row 2 nonzero has `P_1(b) = c` (`par1_of_rowJ`): by `RowJ` (row 2 nonzero gives
`e1(c) ≤ e1(b)`), and `b` is not the bump column `(e0 c + 1, e1 c, 1)` of `c` (it is counted), while row 0 of `b` is
`e0 c + 1` and row 2 is `1`, so `e1(b) ≠ e1(c)`.  So the level field of `nn` (`ArgChZ4`) holds at once when row 2 of
`b` is nonzero, and the chain `ArgChZ6` asks it only when row 2 of `b` is `0`: then `v_T(b) = v_M(b)`, or
`P_1(b) = c`, or `P_1(b) = r`.  The leaf `C1ArgChZ6` is `C1ArgChZ5` with `ArgChZ6`.  Top theorems
`translation_order_res86`, `translation_surj_res96`.
-/
import Ytosk.V3C1ArgZ5

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- **A counted child with row 2 nonzero has its row-0 parent as row-1 parent** (`RowJ`). -/
theorem par1_of_rowJ {M : Mat} (hX : SInvX M) (hJ : RowJ M) {c b : Nat} (hb : b ∈ CL M c)
    (h2 : entry M 2 b ≠ 0) : par M 1 b = some c := by
  have hcnt : Counted M c b := of_decide_eq_true (List.mem_filter.mp hb).2
  have hpb : par M 0 b = some c := (mem_children_iff.mp (cl_mem_children hb)).2
  have h1 := hJ b c h2 hpb
  have h0 := hX.r0p b c hpb
  have hz := hX.z2 b
  have hne : entry M 1 b ≠ entry M 1 c := by
    intro he
    apply hcnt.1
    show M.getD b (0, 0, 0) = (entry M 0 c + 1, entry M 1 c, 1)
    have e0 : (M.getD b (0, 0, 0)).1 = entry M 0 c + 1 := h0
    have e1 : (M.getD b (0, 0, 0)).2.1 = entry M 1 c := he
    have e2 : (M.getD b (0, 0, 0)).2.2 = 1 := by
      have : entry M 2 b = (M.getD b (0, 0, 0)).2.2 := rfl
      omega
    exact Prod.ext e0 (Prod.ext e1 e2)
  have hlt : entry M 1 c < entry M 1 b := by omega
  rw [par1_find M b, ancL_eq hpb]
  simp [hlt]

/-- **The chain of frames below `r` with the level field only at row 2 equal to `0`**. -/
inductive ArgChZ6 (N M : Mat) (τ ρ : Valn) (r : Nat) : Nat → Prop
  | nil {c : Nat} : CL M c = [] → ArgChZ6 N M τ ρ r c
  | nn {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      ¬ ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (entry M 2 b = 0 → τ.v b = ρ.v b ∨ par M 1 b = some c ∨ par M 1 b = some r) → ArgChZ6 N M τ ρ r c
  | tt {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (pre ≠ [] → (∀ g ∈ summands (argT N τ b), ¬ g < psi (succ (ρ.v b)) z z) →
        (∀ g ∈ summands (argT M ρ b), ¬ g < psi (succ (ρ.v b)) z z) →
        lt (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (argT N τ b) = true) →
      ArgChZ6 N M τ ρ r b → ArgChZ6 N M τ ρ r c

/-- **`ArgChZ4` from `ArgChZ6`**: at row 2 nonzero, `P_1(b) = c` (`par1_of_rowJ`). -/
theorem argZ4_of_Z6 {N M : Mat} {τ ρ : Valn} {r : Nat} (hX : SInvX M) (hJ : RowJ M) :
    ∀ {c : Nat}, ArgChZ6 N M τ ρ r c → ArgChZ4 N M τ ρ r c := by
  intro c h
  induction h with
  | nil h => exact ArgChZ4.nil h
  | @nn c b pre hM' hn hlev =>
    refine ArgChZ4.nn hM' hn ?_
    by_cases h2 : entry M 2 b = 0
    · rcases hlev h2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h2, h⟩)
    · exact Or.inr (Or.inl (par1_of_rowJ hX hJ (show b ∈ CL M c by rw [hM']; simp) h2))
  | @tt c b pre hM' ht hF3 _ ih => exact ArgChZ4.tt hM' ht hF3 ih

/-- **Residual (t2, C1):** `C1ArgChZ5` with the chain `ArgChZ6`. -/
def C1ArgChZ6 (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ∀ pre b, CL M r = pre ++ [b] →
      ChTrig (ρ.v r) (spArg (ρ.v r) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (pre ≠ [] → (∀ g ∈ summands (argT (M.take (r + L)) τ b), ¬ g < psi (succ (ρ.v b)) z z) →
        (∀ g ∈ summands (argT M ρ b), ¬ g < psi (succ (ρ.v b)) z z) →
        lt (spArg (ρ.v r) z (sumN (pre.map ρ.o))) (argT (M.take (r + L)) τ b) = true) ∧
      ArgChZ6 (M.take (r + L)) M τ ρ r b

theorem c1ArgChZ5_of_Z6 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (h : C1ArgChZ6 M ρ) : C1ArgChZ5 M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ pre b hcl ht
  obtain ⟨hB, hZ⟩ := h r L hlen hr q hq hqr hncl hun τ hτ pre b hcl ht
  obtain ⟨hX, hJ⟩ := sInvXJ_std C.std C.ne
  exact ⟨hB, argZ4_of_Z6 hX hJ hZ⟩

theorem c1ArgChZ2_of_Z6 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (hSib : HSibColV3)
    (h : C1ArgChZ6 M ρ) : C1ArgChZ2 M ρ :=
  c1ArgChZ2_of_Z5 C hSib (c1ArgChZ5_of_Z6 C h)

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
    (hChZ6 : T2AtV3 (fun M ρ => ACpF.C1ArgChZ6 M ρ))
    (hAbsC1 : T2AtV3 (fun M ρ => ACpF.C1AbsW M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hChZ6 hAbsC1 hLast2 hCopy hKG3

/-- **The top theorem with `C1ArgChZ6`** (2026-12-11): `translation_order_res85` with the level field only at row 2
equal to `0` (`c1ArgChZ5_of_Z6`). -/
theorem translation_order_res86
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res83 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChZ2_of_Z6 C hSib3 (hChZ6 M ρ rk C hz h2))
    hAbsC1 hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res96
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res93 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChZ2_of_Z6 C hSib3 (hChZ6 M ρ rk C hz h2))
    hAbsC1 hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end

#print axioms translation_order_res86
#print axioms translation_surj_res96

end Ytosk.V3Main.SeedPF
