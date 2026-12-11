/-
**The level field of the C1 chain only where `b` upgrades** (2026-12-11).

The field of `nn` in `ArgChZ2` is `v_T(b) = v_M(b)`, or `P_1(b) = c`, or row 2 of `b` is `0` and `v(k) ≤ v(c)` for
every `k` that `b` upgrades to.  At row 2 nonzero, `P_1(b) = c` (`par1_of_rowJ`); at row 2 equal to `0` without an
upgrade the last alternative holds (there is no `k`).  So the chain `ArgChZ7` asks the field only when row 2 of `b` is
`0` and `b` upgrades: `v_T(b) = v_M(b)`, or `P_1(b) = c`, or `P_1(b) = r` (then `v(k) ≤ v(c₀) ≤ v(c)` as in
`argZ2_of_Z4`).  The leaf `C1ArgChZ7` is `C1ArgChZ6` with `ArgChZ7`.  Top theorems `translation_order_res87`,
`translation_surj_res97`.
-/
import Ytosk.V3C1ArgZ6

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- **The chain of frames below `r` with the level field only where `b` upgrades with row 2 equal to `0`**. -/
inductive ArgChZ7 (N M : Mat) (τ ρ : Valn) (r : Nat) : Nat → Prop
  | nil {c : Nat} : CL M c = [] → ArgChZ7 N M τ ρ r c
  | nn {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      ¬ ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (entry M 2 b = 0 → upg M b ≠ none → τ.v b = ρ.v b ∨ par M 1 b = some c ∨ par M 1 b = some r) →
      ArgChZ7 N M τ ρ r c
  | tt {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (pre ≠ [] → (∀ g ∈ summands (argT N τ b), ¬ g < psi (succ (ρ.v b)) z z) →
        (∀ g ∈ summands (argT M ρ b), ¬ g < psi (succ (ρ.v b)) z z) →
        lt (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (argT N τ b) = true) →
      ArgChZ7 N M τ ρ r b → ArgChZ7 N M τ ρ r c

/-- **`ArgChZ2` from `ArgChZ7`**, given that every upgrade target of a column at or below `c₀` with `P_1 = r` has
`v ≤ v(c₀)` (as in `argZ2_of_Z4`). -/
theorem argZ2_of_Z7 {N M : Mat} {τ ρ : Valn} {r c0 : Nat} {Lc : List Nat} (hX : SInvX M) (hJ : RowJ M)
    (hcl : CL M r = Lc ++ [c0])
    (H : ∀ b k, Anc0 M c0 b → par M 1 b = some r → upg M b = some k → ρ.v k ≤ ρ.v c0) :
    ∀ {c : Nat}, ArgChZ7 N M τ ρ r c → (c = r ∨ (Anc0 M c0 c ∧ ρ.v c0 ≤ ρ.v c)) → ArgChZ2 N M τ ρ c := by
  intro c h
  induction h with
  | nil h => intro _; exact ArgChZ2.nil h
  | @nn c b pre hM' hn hlev =>
    intro hI
    refine ArgChZ2.nn hM' hn ?_
    have hbm : b ∈ CL M c := by rw [hM']; simp
    by_cases h2 : entry M 2 b = 0
    swap
    · exact Or.inr (Or.inl (par1_of_rowJ hX hJ hbm h2))
    cases hu : upg M b with
    | none =>
      exact Or.inr (Or.inr ⟨h2, fun k hk => by cases hk⟩)
    | some k0 =>
      rcases hlev h2 (by rw [hu]; simp) with h | h | hp1
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      rcases hI with hcr | ⟨hAc, hvc⟩
      · exact Or.inr (Or.inl (hcr ▸ hp1))
      have hbc : par M 0 b = some c := (mem_children_iff.mp (cl_mem_children hbm)).2
      exact Or.inr (Or.inr ⟨h2, fun k hk => le_trans (H b k (Anc0.step hbc hAc) hp1 (hu.trans hk)) hvc⟩)
  | @tt c b pre hM' ht hF3 _ ih =>
    intro hI
    have hbc : par M 0 b = some c :=
      (mem_children_iff.mp (cl_mem_children (show b ∈ CL M c by rw [hM']; simp))).2
    refine ArgChZ2.tt hM' ht hF3 (ih ?_)
    rcases hI with hcr | ⟨hAc, hvc⟩
    · subst hcr
      have h := hM'.symm.trans hcl
      have hb : b = c0 := by
        have := congrArg List.getLast? h
        simpa using this
      subst hb
      exact Or.inr ⟨Anc0.refl _, le_refl _⟩
    · exact Or.inr ⟨Anc0.step hbc hAc, le_trans hvc (v_le_of_trig ht)⟩

/-- **Residual (t2, C1):** `C1ArgChZ6` with the chain `ArgChZ7`. -/
def C1ArgChZ7 (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ∀ pre b, CL M r = pre ++ [b] →
      ChTrig (ρ.v r) (spArg (ρ.v r) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (pre ≠ [] → (∀ g ∈ summands (argT (M.take (r + L)) τ b), ¬ g < psi (succ (ρ.v b)) z z) →
        (∀ g ∈ summands (argT M ρ b), ¬ g < psi (succ (ρ.v b)) z z) →
        lt (spArg (ρ.v r) z (sumN (pre.map ρ.o))) (argT (M.take (r + L)) τ b) = true) ∧
      ArgChZ7 (M.take (r + L)) M τ ρ r b

/-- **`C1ArgChZ2` from `C1ArgChZ7` and `HSibColV3`**: the first frame as in `c1ArgChZ4_of_Z5`, the values as in
`c1ArgChZ2_of_Z4`. -/
theorem c1ArgChZ2_of_Z7 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (hSib : HSibColV3)
    (h : C1ArgChZ7 M ρ) : C1ArgChZ2 M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ
  have I := coreW C.S C.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std C.std C.ne
  by_cases hnil : CL M r = []
  · exact ArgChZ2.nil hnil
  obtain ⟨Lc, c0, hcl⟩ : ∃ Lc c0, CL M r = Lc ++ [c0] :=
    ⟨(CL M r).dropLast, (CL M r).getLast hnil, (List.dropLast_append_getLast hnil).symm⟩
  have hZ : ArgChZ7 (M.take (r + L)) M τ ρ r r := by
    by_cases ht : ChTrig (ρ.v r) (spArg (ρ.v r) z (sumN (Lc.map ρ.o))) (ρ.v c0) (argT M ρ c0)
    · obtain ⟨hB, hZ⟩ := h r L hlen hr q hq hqr hncl hun τ hτ Lc c0 hcl ht
      exact ArgChZ7.tt hcl ht hB hZ
    · have hbch : c0 ∈ children M r := cl_mem_children (show c0 ∈ CL M r by rw [hcl]; simp)
      exact ArgChZ7.nn hcl ht
        (fun _ _ => Or.inr (Or.inl (c1_par1_child C.std C.ne I hlen hr hq hqr hncl c0 hbch)))
  have hpq0 : par M 0 q = some r := par0_q_t2 C.std C.ne I hlen hr hq hqr
  have hc0m : c0 ∈ CL M r := by rw [hcl]; simp
  have hc0ch : c0 ∈ children M r := cl_mem_children hc0m
  have hc0q : c0 ≤ q := c1_child_le_q hX hlen hq hpq0 hc0ch
  have hU := sibColU_of_3 C.std C.ne I.cons I.rank I.good (hSib M ρ rk C.std C.ne I.cons I.rank I.good)
  have hW := sibColW_of_U hX I.cons I.good hU
  have hcc := c1_child_col C.std C.ne I hlen hr hq hqr hncl
  have H : ∀ b k, Anc0 M c0 b → par M 1 b = some r → upg M b = some k → ρ.v k ≤ ρ.v c0 := by
    intro b k hAb hp1 hu
    rcases c1_upg_target hX hlen hq hpq0 hc0ch hAb hp1 hu with rfl | ⟨hk, h1, h2⟩
    · exact le_refl _
    · exact AC2.sibColW_far hW I.sd (k - c0) c0 k (le_refl _) hc0ch hk h1
        ((hcc c0 hc0ch hc0q).trans (hcc k hk h2).symm)
  exact argZ2_of_Z7 hX hJ hcl H hZ (Or.inl rfl)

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
    (hChZ7 : T2AtV3 (fun M ρ => ACpF.C1ArgChZ7 M ρ))
    (hAbsC1 : T2AtV3 (fun M ρ => ACpF.C1AbsW M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hChZ7 hAbsC1 hLast2 hCopy hKG3

/-- **The top theorem with `C1ArgChZ7`** (2026-12-11): the level field only where `b` upgrades with row 2 equal to
`0` (`c1ArgChZ2_of_Z7`). -/
theorem translation_order_res87
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res83 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChZ2_of_Z7 C hSib3 (hChZ7 M ρ rk C hz h2))
    hAbsC1 hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res97
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res93 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChZ2_of_Z7 C hSib3 (hChZ7 M ρ rk C hz h2))
    hAbsC1 hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end

#print axioms translation_order_res87
#print axioms translation_surj_res97

end Ytosk.V3Main.SeedPF
