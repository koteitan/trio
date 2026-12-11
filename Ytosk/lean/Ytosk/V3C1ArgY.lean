/-
**The argument of `o_M(r)` is high** (2026-12-11).

`C1ArgChM` (`V3C1ArgM.lean`) asks that every summand of `Y` (the argument of `o_M(r)`) is at least `Ω_{V+1}`.  This is
the argument of `x1_high` for `M` in place of `T = M.take x`: the counted children of `r` agree in `T` and `M`
(`cl_C`); in `T` they all have `v > qnS` (`decP` of the last one and the order of the values); the drop relation `PV2`
gives `v_T(d) ≤ v_M(d)`, so in `M` too; so every summand of `Y` is at least `Ω_{qnS+1} > Ω_{V+1}`.  `decP` is a field of
`SeedPFResV3`, which the top theorems already derive (`hPF_of_Q22`).  `C1ArgChY` is `C1ArgChM` without this field;
top theorems `res79`, `res89`.
-/
import Ytosk.V3C1ArgM
import Ytosk.V3TopC1

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- **The summands of `Y` are at least `Ω_{V+1}`** (C1, from `decP` and the drop). -/
theorem y_high {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hun : upg M (r + L - 1) = none) (hCR : CRel M ρ r L q) :
    ∀ g ∈ summands (argT M ρ r), ¬ g < psi (succ (ρ.v r)) z z := by
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hVV := qnS_gt M ρ r L q
  obtain ⟨hC1, _, hG1, hd1⟩ := t2_drop_ctxV3 I (C.drop (by omega)) hlen
  have hrT : r < (M.take (r + L)).length := by rw [List.length_take]; omega
  have hCLM : CL M r = CL (M.take (r + L)) r := cl_C C.std C.ne I hlen hr hq hqr hncl hun
  -- in `T`, every counted child of `r` has `v` above `qnS`
  have hcntd : ∀ d ∈ CL (M.take (r + L)) r, qnS M ρ r L q < (drop1 M (r + L) rk).v d := by
    intro d hdCL
    obtain ⟨_, hdec⟩ := cl_vals hC1 hG1 hrT
    rcases (CL (M.take (r + L)) r).eq_nil_or_concat with hnil | ⟨Lc, c0, hLc⟩
    · rw [hnil] at hdCL; simp at hdCL
    rw [List.concat_eq_append] at hLc
    obtain ⟨s, y, hc0, hs0⟩ := hCR.decP _ hC1 Lc c0 hLc
    have hc0T : c0 < (M.take (r + L)).length :=
      (mem_children (cl_mem_children (show c0 ∈ CL (M.take (r + L)) r by rw [hLc]; simp))).2
    have hdT := (mem_children (cl_mem_children hdCL)).2
    have hvc0 : (drop1 M (r + L) rk).v c0 = s := by
      rw [o_cl_eq hC1 hG1 hc0T] at hc0; simp only [psi.injEq] at hc0; exact hc0.1
    have hle : (drop1 M (r + L) rk).o c0 ≤ (drop1 M (r + L) rk).o d := by
      rw [hLc] at hdCL hdec
      rcases List.mem_append.mp hdCL with h | h
      · exact (List.pairwise_append.mp (List.pairwise_map.mp hdec)).2.2 d h c0 (by simp)
      · simp at h; rw [h]
    have hl := lev_le_of_le hle
    rw [o_cl_eq hC1 hG1 hc0T, o_cl_eq hC1 hG1 hdT] at hl
    simp only [lev_psi] at hl
    rw [hvc0] at hl
    exact lt_of_lt_of_le hs0 hl
  -- in `M` too: `v_T(d) ≤ v_M(d)` by the drop
  have hcntM : ∀ d ∈ CL M r, qnS M ρ r L q < ρ.v d := by
    intro d hd
    have hdT : d ∈ CL (M.take (r + L)) r := by rw [← hCLM]; exact hd
    have hdx : d < r + L := by
      have := (mem_children (cl_mem_children hdT)).2; rw [List.length_take] at this; omega
    have hle : (drop1 M (r + L) rk).v d ≤ ρ.v d := by
      rcases (hd1 d hdx).2.1 with h | ⟨h, _⟩
      · rcases h with h | h
        · rw [h]
        · exact le_of_lt h.1
      · exact le_of_lt h.1
    exact lt_of_lt_of_le (hcntd d hdT) hle
  have hq1 : ∀ g ∈ summands (argT M ρ r), ¬ g < Om (succ (qnS M ρ r L q)) := by
    unfold argT
    have hsing : ∀ t ∈ (CL M r).map ρ.o, Single t := by
      intro t ht
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
      exact single_o I.cons I.good (mem_children (cl_mem_children hd)).2
    apply summands_spArg_ge _ z (isOT_sumN _ (fun t ht => (hsing t ht).1)) (by simp [summands])
    intro g hg hlt
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (summands_sumN_sub hsing g hg)
    have hdM := (mem_children (cl_mem_children hd)).2
    have hlt' := hcntM d hd
    obtain ⟨y, hy⟩ := o_psi_sub I.cons hdM
    rw [sf_ot (I.good.ot_v d hdM)] at hy
    rw [hy, Om] at hlt
    rcases psi_lt_psi_z_iff.mp hlt with h | ⟨_, h⟩
    · exact lt_irrefl' _ (lt_of_lt_of_le h (succ_le_of_lt hlt'))
    · exact not_lt_z _ h
  intro g hg hlt
  apply hq1 g hg
  have hOm : psi (succ (ρ.v r)) z z < Om (succ (qnS M ρ r L q)) := by
    rw [Om]
    exact psi_lt_psi_z_iff.mpr (Or.inl (lt_of_le_of_lt (succ_le_of_lt hVV) (lt_succ_self _)))
  exact lt_trans hlt hOm

/-- **Residual (t2, C1), about `M` and `M.take x`:** the chain of frames, with the counted children of `M` only, exists
at `r`. -/
def C1ArgChY (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ArgChM (M.take (r + L)) M τ ρ r

/-- **`C1ArgChM` from `C1ArgChY`** and the seed relations. -/
theorem c1ArgChM_of_Y {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hPF : SeedPFResV3 M ρ) (h : C1ArgChY M ρ) : C1ArgChM M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ
  exact ⟨h r L hlen hr q hq hqr hncl hun τ hτ,
    y_high C hlen hr hq hqr hncl hun (hPF.C1 r L q hlen hr hq hqr hncl hun).1⟩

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
    (hChY : T2AtV3 (fun M ρ => ACpF.C1ArgChY M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hChY hLast2 hCopy hKG3

/-- The seed relations, from the C2 chain path (as in the top theorems). -/
theorem hPF_of_R15 : T2AtV3 (fun M ρ => SeedPFResV3 M ρ) :=
  hPF_of_Q22 hSib3 (AC2.hVF21_of_R11 hBXU2 hSib3
    (AC2.hC2PathR11_of_R12 (AC2.hC2PathR12_of_R13
      (AC2.hC2PathR13_of_R14 AC2.hBO_holds (AC2.hC2PathR14_of_R15 hC2PathR15)))))

/-- **The top theorem with `C1ArgChY`** (2026-12-11): `res78` with `C1ArgChM` from `C1ArgChY` (`c1ArgChM_of_Y`). -/
theorem translation_order_res79
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res78 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChM_of_Y C
      (hPF_of_R15 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hChY hLast2 hCopy hKG3 M ρ rk C hz h2)
      (hChY M ρ rk C hz h2)) hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res89
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res88 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChM_of_Y C
      (hPF_of_R15 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hChY hLast2 hCopy hKG3 M ρ rk C hz h2)
      (hChY M ρ rk C hz h2)) hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.y_high
#print axioms Ytosk.ACpF.c1ArgChM_of_Y
#print axioms Ytosk.V3Main.SeedPF.translation_order_res79
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res89
