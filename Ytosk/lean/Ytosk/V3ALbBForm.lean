/-
**lb-t2-bump, case C1: the form of the argument of `o_M(r)` (2026-11-15, agent LbB).**

`c1Form_holds` : `C1Form` (V3ALbBFlow) holds. In the case C (`q = P_0(x) ≠ r`), `CL M r ≠ []` (`t2_qn_struct`), and
the last counted child `c₀` of `r` has row 1 nonzero: `q` is a child of `r` with row 1 above that of `r`, the
children of `r` do not increase from left to right (`SibDec`), and no child of `r` comes after `q`. So
`v(c₀) ≠ 0`, the value `o(c₀)` is not `1`, and the state after `c₀` is not `0` and not a successor
(`step_ne_z`, `step_not_succ`, `step_not_succ_succ`).

- `hCntRoot2Bump_of_leaves3` : `HCntRoot2Bump` from the order residuals and the three open statements
  `C1RuleC`, `C1RuleB`, `BumpBase SubC2`.
-/
import Ytosk.V3ALbBAll

namespace Ytosk.ALbB
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **`C1Form` holds**: in the case C the argument of `o_M(r)` is not `0` and not a successor. -/
theorem c1Form_holds : C1Form := by
  intro M ρ rk Ctx hz h2 r L q hlen hr hq hqr hncl hun
  have hM := Ctx.std
  have hS := Ctx.ne
  have I : Inv3W M ρ rk := coreW Ctx.S Ctx.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  obtain ⟨hpq, hnqT, hxb⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrq : r < q := par_lt M 0 _ _ hpq
  -- `CL M r ≠ []`
  have hq' : par M 0 (r + L) = some (r + (q - r)) := by rw [show r + (q - r) = q by omega]; exact hq
  have hpq' : par M 0 (r + (q - r)) = some r := by rw [show r + (q - r) = q by omega]; exact hpq
  obtain ⟨_, _, _, _, hCLne⟩ := t2_qn_struct hX hJ hlen hr hq' (by omega) hpq'
  rcases List.eq_nil_or_concat (CL M r) with h | ⟨Lc, c0, hCL0⟩
  · exact absurd h hCLne
  have hCL : CL M r = Lc ++ [c0] := by rw [hCL0, List.concat_eq_append]
  have hc0 : c0 ∈ children M r := cl_mem_children (by rw [hCL]; simp)
  have hc0M : c0 < M.length := (mem_children hc0).2
  have hrc0 : r < c0 := (mem_children hc0).1
  have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
  -- row 1 of `q` is above that of `r`
  have he1q : entry M 1 r < entry M 1 q := by
    have h1 := par1_entry_lt (par1_x_r (by omega) I.z2 I.z1 hr)
    have : entry M 1 (r + L) = entry M 1 q := by
      have : entry M 1 (r + L) = (col M (r + L)).2.1 := rfl; rw [this, hxb]; rfl
    omega
  -- row 1 of `c₀` is nonzero
  have he1c0 : entry M 1 c0 ≠ 0 := by
    by_cases hcq : c0 = q
    · rw [hcq]; omega
    · obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hc0
      have hq2 : q ∈ l2 := by
        have hmem : q ∈ l1 ++ c0 :: l2 := by rw [← hsplit]; exact hqM
        rcases List.mem_append.mp hmem with h | h
        · -- `q` before `c₀`: then `c₀` lies in the subtree of `q`
          exfalso
          have hsorted := children_sorted M r
          rw [hsplit] at hsorted
          have hqc : q < c0 := (List.pairwise_append.mp hsorted).2.2 q h c0 (by simp)
          have hAqx : Anc0 M q (r + L) := Anc0.step hq (Anc0.refl q)
          have hAqc : Anc0 M q c0 := anc_between hAqx c0 (by omega) (by omega)
          have := (anc0_par hAqc (by omega) (mem_children_iff.mp hc0).2).le
          omega
        · rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm hcq
          · exact h
      have hle := sib_le I.sd l2 l1 c0 hsplit q hq2
      rw [entry_col M q, entry_col M c0, I.r0p q r hpq, I.r0p c0 r (mem_children_iff.mp hc0).2] at hle
      unfold colLe at hle
      simp only at hle
      omega
  have hvc0 : ρ.v c0 ≠ z := v_ne_z_of_e1 I.cons hc0M he1c0
  -- the argument of `r` is the state after `c₀`
  obtain ⟨hsing, hdec⟩ := cl_vals I.cons I.good hrM
  have hoc : ρ.o c0 = psi (ρ.v c0) (argT M ρ c0) z := o_cl_eq I.cons I.good hc0M
  rw [hCL, List.map_append, List.map_singleton, hoc] at hsing hdec
  have hot : isOT (psi (ρ.v c0) (argT M ρ c0) z) = true := by rw [← hoc]; exact I.good.ot_o c0 hc0M
  have hXe : argT M ρ r =
      step (ρ.v r) (spArg (ρ.v r) z (sumN (Lc.map ρ.o))) (ρ.v c0) (argT M ρ c0) z := by
    show spArg (ρ.v r) z (sumN ((CL M r).map ρ.o)) = _
    rw [hCL, List.map_append, List.map_singleton, hoc, spArg_snoc hsing hdec]
  rw [hXe]
  refine ⟨LB.step_ne_z hot, ?_⟩
  by_cases hys : isSucc (argT M ρ c0) = true
  · obtain ⟨Y, hY⟩ : ∃ Y, argT M ρ c0 = app Y one := ⟨_, (init_app_one hys).symm⟩
    rw [hY] at hot ⊢
    exact LB.step_not_succ_succ hot
  · have hys' : isSucc (argT M ρ c0) = false := by simpa using hys
    apply LB.step_not_succ hot hys'
    intro h1; unfold one at h1
    exact hvc0 (T.psi.inj h1).1

/-- **`HCntRoot2` on class bump** from the order residuals and the three open statements `C1RuleC`, `C1RuleB`,
`BumpBase SubC2`. -/
theorem hCntRoot2Bump_of_leaves3 (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib : HSibColV2)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hRC : C1RuleC) (hRB : C1RuleB) (hC2 : BumpBase SubC2) : HCntRoot2Bump :=
  hCntRoot2Bump_of_leaves hDV hF hBXU2 hSib hVF21 hQNd hSC hInv c1Form_holds hRC hRB hC2

end Ytosk.ALbB

#print axioms Ytosk.ALbB.c1Form_holds
#print axioms Ytosk.ALbB.hCntRoot2Bump_of_leaves3
