/-
**`C1LevT` from a statement about `M` and `M.take x` alone** (2026-12-11).

`C1LevT` asks: in case C1, every path level `u ≤ V` of `r` in `N = M[n]` is a level of `r` in `T = M.take x`.
The path levels of `r` in `N` are path levels of `r` in `M`: the frames of the chain lie at strict row-0 ancestors of
`r`, which are below `x` and not seed columns, so `FrameShapeXU` holds there (`AC2.frameShape_below`) and each frame
that rewrites in `N` rewrites in `M` (`pathLv_of_shapeXRU`).  So `C1LevT` follows from `C1LevTM`: every path level
`u ≤ V` of `r` in `M` is a level of `r` in `T`, or `C1DomAt` holds there.  (Both residuals were restated on
2026-12-11 with the alternative `C1DomAt`: on a standard matrix of 15 columns the frame of `r` at the root rewrites
in `M` and ties in `T`, so `0` is a path level of `r` in `M` and `M[n]` and not in `T`.)
-/
import Ytosk.V3C1Jump
import Ytosk.V3AC2Root
import Ytosk.WfT2R1U

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- **Residual (t2, C1), about `M` and `M.take x`:** a path level `u ≤ V` of `r` in `M` is a level of `r` in
`M.take x`, or the frame of `q` satisfies its condition there (`C1DomAt`).  Restated 2026-12-11: the former form
without the second alternative is false (a standard matrix of 15 columns, the frame `(0, r)` ties in `M.take x`). -/
def C1LevTM (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ∀ u, PathLvAll M ρ r u → ¬ lt (ρ.v r) u = true →
      LevAt (M.take (r + L)) τ r u ∨ C1DomAt M ρ r L q τ u

/-- **The path levels of a row-0 ancestor of `r` in `M[n]` are path levels in `M`** (`t = 2`, `q ≠ r`). -/
theorem pathLv_anc_N_M {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hB : T2BelowAtV3U2 M ρ)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ) :
    ∀ c, Anc0 M c r → ∀ u, PathLvAll (G2 M r L n) σ c u → PathLvAll M ρ c u := by
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hpq : par M 0 q = some r := (c_q_facts C.std C.ne I hlen hr hq hqr hncl).1
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hrx : r < r + L := par_lt M 2 _ _ hr
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hcr
    have hcrl : c ≤ r := hcr.le
    have hcl : c < r + L := by omega
    -- the parent of `c` is the same in `N` and in `M`
    have hparN : ∀ k, par (G2 M r L n) 0 c = some k → par M 0 c = some k := by
      intro k hk
      have h1 := par_take (G2 M r L n) (k := r + L) 0 c hcl
      rw [gexp_take_x hlen (show 1 ≤ n by omega), par_take M 0 c hcl] at h1
      rw [h1]; exact hk
    apply pathLv_of_shapeXRU (coreW C.S C.I).cons hCN
    · intro k hk
      have hkM := hparN k hk
      have hkc : k < c := par_lt M 0 _ _ hkM
      have hns : ¬ T2SeedCol M r L k := by
        rintro (⟨⟨_, hkr⟩ | ⟨q', hq', _, hpk⟩⟩ | ⟨q', hq', _, hkq⟩)
        · omega
        · rw [hq] at hq'; cases hq'
          rw [hpq] at hpk; cases hpk; omega
        · rw [hq] at hq'; cases hq'; omega
      exact AC2.frameShape_below C hz h2 hB hlen hr hn hCN hGN (by omega) hns
    · intro k u hk hku
      have hkM := hparN k hk
      have hkc : k < c := par_lt M 0 _ _ hkM
      exact ih k hkc ((anc0_of_par M 0 k c hkM).trans hcr) u hku

/-- **`C1LevT` from `C1LevTM`** at every step context. -/
theorem c1LevT_of_M (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hM : T2AtV3 (fun M ρ => C1LevTM M ρ)) : T2AtV3 (fun M ρ => C1LevT M ρ) := by
  intro M ρ rk C hz h2 r L hlen hr q hq hqr hncl hupg n hn σ hCN hGN τ hτ u hu hle
  exact hM M ρ rk C hz h2 r L hlen hr q hq hqr hncl hupg τ hτ u
    (pathLv_anc_N_M C hz h2 (hBXU2 M ρ rk C hz h2) hlen hr hq hqr hncl hn hCN hGN r (Anc0.refl r) u hu) hle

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
    (hC2PathR14 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR14 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hLevM : T2AtV3 (fun M ρ => ACpF.C1LevTM M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR14 hInL hLevM hLast2 hCopy hKG3

/-- **The top theorem with `C1LevTM`** (2026-12-11): `res68` with `C1LevT` derived from `C1LevTM`, a statement about
`M` and `M.take x` (`c1LevT_of_M`). -/
theorem translation_order_res69
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res68 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR14 hInL
    (c1LevT_of_M hBXU2 hLevM) hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res79
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res78 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR14 hInL
    (c1LevT_of_M hBXU2 hLevM) hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.pathLv_anc_N_M
#print axioms Ytosk.ACpF.c1LevT_of_M
#print axioms Ytosk.V3Main.SeedPF.translation_order_res69
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res79
