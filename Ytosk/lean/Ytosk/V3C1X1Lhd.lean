/-
**`C1X1ClM` from `X₁ ⊴ Y`** (2026-12-11).

Case C1, `T = M.take x`, `o_M(r) = ψ_V(Y)`.  If the argument `X₁` of `r` in `T` is `⊴` the argument `Y` of `r` in `M`
(`LhdE`, at the level of the arguments) and `Y` is high (every summand at least `Ω_{V+1}`), then `X₁` is closed at
every path level `u` of `r` in `M`: the level is `v_M(k)` for a column `k` with `o_M(k) = ψ_u(Y)` (`path_arg` in `M`),
so `Y` is closed at `u` by the standard form of `o_M(k)`, and Buchholz's Lemma 3.4 (`lhd_comps`) carries the
closedness from `Y` to `X₁`.  Measured: `X₁ ◁ Y` (never equal) and `Y` high in every C1 matrix of the eight sets of
`c1-lev-t` (`probe_x1lhd.py`).
-/
import Ytosk.V3C1LevX

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- **Residual (t2, C1), about `M` and `M.take x`:** `o_M(r) = ψ_V(Y)` with every summand of `Y` at least
`Ω_{V+1}`, and the argument `X₁` of `r` in `M.take x` is `⊴ Y`. -/
def C1X1Lhd (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ∃ Y, ρ.o r = psi (ρ.v r) Y z ∧
      (∀ g ∈ summands Y, ¬ g < psi (succ (ρ.v r)) z z) ∧ LhdE (t2X1 M r L τ) Y

/-- **`C1X1ClM` from `C1X1Lhd`** (Lemma 3.4 at the path levels of `r` in `M`). -/
theorem c1X1ClM_of_lhd {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (h : C1X1Lhd M ρ) :
    C1X1ClM M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ u hu _ _ g hg
  obtain ⟨Y, hoY, hhi, hl⟩ := h r L hlen hr q hq hqr hncl hun τ hτ
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  obtain ⟨k, hk, rfl, hok⟩ := ACpF.path_arg C.I.cons C.I.good (x := r + L) (by omega) hu hA hoY hhi
  have hot := C.I.good.ot_o k hk
  rw [hok] at hot
  have hYcl : ∀ g ∈ comps (ρ.v k) Y, g < Y := (isOT_psi_iff.mp hot).2.2.2.2
  rcases hl with he | hl
  · rw [he] at hg ⊢; exact hYcl g hg
  · refine lhd_comps hl hYcl ?_ g hg
    intro g' hg'
    have hg'z : g' = z := by simpa [Gc, comps] using hg'
    subst hg'z
    revert hg
    cases t2X1 M r L τ with
    | z => intro hg; simp [comps] at hg
    | psi a b c => intro _; exact z_lt_psi a b c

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
    (hX1L : T2AtV3 (fun M ρ => ACpF.C1X1Lhd M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hX1L hLast2 hCopy hKG3

/-- **The top theorem with `C1X1Lhd`** (2026-12-11): `res74` with `C1X1ClM` from `X₁ ⊴ Y` (`c1X1ClM_of_lhd`). -/
theorem translation_order_res75
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res74 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1X1ClM_of_lhd C (hX1L M ρ rk C hz h2)) hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res85
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res84 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1X1ClM_of_lhd C (hX1L M ρ rk C hz h2)) hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.c1X1ClM_of_lhd
#print axioms Ytosk.V3Main.SeedPF.translation_order_res75
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res85
