/-
**The top theorems with the restated `C1LevTM`** (2026-12-11).

`C1AncRwY` (the hypothesis of `res71`, `res72`) is false: on the standard matrix
(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,2,0)(2,2,1)(3,2,1)(4,1,0)(3,2,1)
(case C1: `x = 14`, `r = 7`, `q = 11`) the frame `(0, r)` rewrites in `M` and ties in `T = M.take x`
(`B = ψ_{ψ_{Ω}(0)}(0) = y′`), so `0` is a path level of `r` in `M` and in `M[n]` (`n = 2, 3`) and not a level of `r`
in `T`.  So the former `C1LevTM` and `C1LevT` were false too; both now have the alternative `C1DomAt` (the condition
of the frame of `q` at the level), and the lit route (`t2VRASeedCLast_of_lit`) uses it directly.

Here: `res73` = `res69` with the C2 leaf of `res72` (`C2ChainPathR15`); its C1 leaf is the restated `C1LevTM`.
`C1Lit` holds without its level premise (`c1LitA_holds`), so `C1LevTM` follows from the closedness of `X₁` at the
path levels of `r` in `M` that are not levels of `r` in `T` (`C1X1ClM`, `c1LevTM_of_cl`): `res74`.
-/
import Ytosk.V3C2Tgt

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- `C1Lit` without the level premise: at every level `u ≤ V`, a component of `s′ = qnS` at `u` is a component of
`V` or of `X₁` at `u`. -/
def C1LitA (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ∀ u, ¬ lt (ρ.v r) u = true →
      ∀ g ∈ comps u (qnS M ρ r L q), g ∈ comps u (ρ.v r) ∨ g ∈ comps u (t2X1 M r L τ)

/-- **`C1LitA` holds**: the proofs of the topped case (`c1Lit_top`) and of the untopped case (`c1LitUA_jump`) do not
use the level. -/
theorem c1LitA_holds {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) : C1LitA M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hq' : par M 0 (r + L) = some (r + (q - r)) := by
    have hpq := par0_q_t2 hM hS I hlen hr hq hqr
    have := par_lt M 0 q r hpq
    rw [show r + (q - r) = q by omega]
    exact hq
  have hpq' : par M 0 (r + (q - r)) = some r := by
    have hpq := par0_q_t2 hM hS I hlen hr hq hqr
    have := par_lt M 0 q r hpq
    rw [show r + (q - r) = q by omega]
    exact hpq
  obtain ⟨_, _, _, _, hCLne⟩ := t2_qn_struct hX hJ hlen hr hq' (by
    have := par_lt M 0 q r (par0_q_t2 hM hS I hlen hr hq hqr)
    omega) hpq'
  have hCLT : CL (M.take (r + L)) r ≠ [] := by
    rw [← cl_C hM hS I hlen hr hq hqr hncl hun]
    exact hCLne
  rcases (CL (M.take (r + L)) r).eq_nil_or_concat with hnil | ⟨Lc, c0, hlast⟩
  · exact False.elim (hCLT hnil)
  rw [List.concat_eq_append] at hlast
  cases ht : topped (M.take (r + L)) c0 with
  | false => exact c1LitUA_jump hM hS I Ctx r L hlen hr q hq hqr hncl hun τ hτ Lc c0 hlast ht
  | true => exact c1Lit_top hM hS I Ctx (c1TopNoKid_holds I) hlen hr hq hqr hncl hun hτ hlast ht

/-- **Residual (t2, C1), about `M` and `M.take x`:** at a path level `u ≤ V` of `r` in `M` that is not a level of `r`
in `T = M.take x`, `X₁` is closed: every component of `X₁` at `u` is below `X₁`.  (At a level of `r` in `T` this is
`x1_closed`.) -/
def C1X1ClM (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ∀ u, PathLvAll M ρ r u → ¬ lt (ρ.v r) u = true →
      ¬ LevAt (M.take (r + L)) τ r u → ∀ h ∈ comps u (t2X1 M r L τ), h < t2X1 M r L τ

/-- **`C1LevTM` from `C1X1ClM`**: at a level that is not a level of `r` in `T`, a component of `s′` is a component of
`V` (`C1LitA`) or a component of `X₁`, which is below `X₁`. -/
theorem c1LevTM_of_cl {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (h : C1X1ClM M ρ) :
    C1LevTM M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ u hu hu2
  by_cases hT : LevAt (M.take (r + L)) τ r u
  · exact Or.inl hT
  · refine Or.inr fun g hg => ?_
    rcases c1LitA_holds C.std C.ne (coreW C.S C.I) C r L hlen hr q hq hqr hncl hun τ hτ u hu2 g hg with h1 | h1
    · exact Or.inr (Or.inr ⟨g, h1, le_refl _⟩)
    · exact Or.inr (Or.inl (Or.inl (le_of_lt (h r L hlen hr q hq hqr hncl hun τ hτ u hu hu2 hT g h1))))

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
    (hLevM : T2AtV3 (fun M ρ => ACpF.C1LevTM M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hLevM hLast2 hCopy hKG3

/-- **The top theorem with the restated `C1LevTM`** (2026-12-11): `res69` with the C2 leaf `C2ChainPathR15`
(`hC2PathR14_of_R15`). -/
theorem translation_order_res73
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res69 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 (AC2.hC2PathR14_of_R15 hC2PathR15) hInL
    hLevM hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res83
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res79 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 (AC2.hC2PathR14_of_R15 hC2PathR15) hInL
    hLevM hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end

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
    (hX1 : T2AtV3 (fun M ρ => ACpF.C1X1ClM M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hX1 hLast2 hCopy hKG3

/-- **The top theorem with `C1X1ClM`** (2026-12-11): `res73` with `C1LevTM` from the closedness of `X₁` at the path
levels of `r` in `M` that are not levels of `r` in `M.take x` (`c1LevTM_of_cl`). -/
theorem translation_order_res74
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res73 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1LevTM_of_cl C (hX1 M ρ rk C hz h2)) hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res84
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res83 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1LevTM_of_cl C (hX1 M ρ rk C hz h2)) hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.V3Main.SeedPF.translation_order_res73
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res83
#print axioms Ytosk.ACpF.c1LitA_holds
#print axioms Ytosk.ACpF.c1LevTM_of_cl
#print axioms Ytosk.V3Main.SeedPF.translation_order_res74
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res84
