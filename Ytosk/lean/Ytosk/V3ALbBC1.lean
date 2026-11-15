/-
**lb-t2-bump, sub-class C1: the base `(o, r)` from a statement about `A` and `A.take x` (2026-11-15, agent LbB).**

Sub-class C of class bump: `q = P_0(x) ≠ r`, and `q` is not the last counted child of `r`. C1: `upg(x − 1) = none`;
C2: `upg(x − 1) = some k`.

In C1 the value of `r` in every `A[n]` is `ψ_V(sh^{n−1}(X₁))` (`seed_r_value_CV3`, V3SeedPF), `X₁` the argument of
`r` in `A.take x`, `sh = sh V s′`, `s′ = v_N(q)`. Its hypothesis `CRel` comes from the order residuals
(`AQS.seedVFResV3R5_of_R21`, field `pf.C1`, `cRel_of`). `X₁ < sh(X₁)` is `c1_strict_holds`. So the base of C1 follows
from a statement that does not mention `N`:

- `BumpC1Star` : at a `t = 2` step in the case C1, the argument `X_M` of `o_A(r)` is not `0`, not a successor, and
  `fsD(X_M, k) ≤ sh^k(X₁)` for every `k`.
- `base_c1` : `BumpC1Star` and the order residuals give `BumpBase SubC1`.
- `hCntRoot2BumpC_of_star` : `HCntRoot2` on the sub-class C from `BumpC1Star` and `BumpBase SubC2`.
-/
import Ytosk.V3ALbBC
import Ytosk.V3AQSQRFree

namespace Ytosk.ALbB
open T Classical Ytosk Ytosk.LB Ytosk.ALbE Ytosk.WfQrL1 Ytosk.WfQrL10
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- Sub-class C1: sub-class C with no upgrade at `x − 1`. -/
def SubC1 (A : Mat) : Prop := SubC A ∧ upg A (A.length - 1 - 1) = none

/-- Sub-class C2: sub-class C with an upgrade at `x − 1`. -/
def SubC2 (A : Mat) : Prop := SubC A ∧ upg A (A.length - 1 - 1) ≠ none

open Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 in
/-- **The statement left for C1**, about `M` and `M.take x` only: the argument `X_M` of `o_M(r)` is not `0`, not a
successor, and `fsD(X_M, k) ≤ sh^k(X₁)`, where `X₁` is the argument of `r` in `M.take x` and
`sh = sh (v(r)) (qnS …)`. -/
def BumpC1Star : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) = 2 →
    ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    argT M ρ r ≠ z ∧ isSucc (argT M ρ r) = false ∧
    ∀ τ, Cons (M.take (r + L)) τ → ∀ k,
      fsD (argT M ρ r) (natT k) ≤ shIt (ρ.v r) (qnS M ρ r L q) (t2X1 M r L τ) k

/-- The iterates of `sh` increase strictly when the first step does. -/
theorem shIt_lt {V V' X : T} (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V')
    (hX : isOT X = true) (h : X < sh V V' X) :
    ∀ j, isOT (shIt V V' X j) = true ∧ shIt V V' X j < shIt V V' X (j + 1)
  | 0 => ⟨hX, h⟩
  | j + 1 => by
    obtain ⟨hot, hlt⟩ := shIt_lt hV hV' hVV hX h j
    have hot' : isOT (shIt V V' X (j + 1)) = true := isOT_sh hV hV' hVV hot
    exact ⟨hot', sh_lt_sh hV hV' (le_of_lt hVV) hot hot' hlt⟩

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 Ytosk.V3Main Ytosk.V3Main.SeedPF
  Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G in
/-- **The base of the sub-class C1** from `BumpC1Star` and the order residuals. -/
theorem base_c1 (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib : HSibColV2)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hStar : BumpC1Star) : BumpBase SubC1 := by
  have hG : HGood3 := fun M ρ rk hM hS hne hC hR => by
    obtain ⟨σ, rkS, I⟩ := hInv M hM hS hne
    exact good3_congr I.good (agree_of_cons I.cons hC I.rank)
  intro A hAs hS hE hz ht hcls hsub ρ rkA hC hRA k σ rk hCN hRN r hr2'
  obtain ⟨⟨r1, q1, hr1', hq1', hncl1⟩, hun'⟩ := hsub
  have S := sInv_std hAs hS
  obtain ⟨hX, hJ⟩ := sInvXJ_std hAs hS
  have hpos : 0 < A.length := List.length_pos_of_ne_nil hE
  have hsrow : TRIO.srow A (A.length - 1) = 2 := by rw [← WfCofH1.lastTy_eq]; exact ht
  obtain ⟨q, hq0, hxb0⟩ := hcls
  have hrx : r < A.length - 1 := par_lt A 2 _ r hr2'
  obtain ⟨L, hLd⟩ : ∃ L, L = A.length - 1 - r := ⟨_, rfl⟩
  have hlen : r + L + 1 = A.length := by omega
  have hL : 0 < L := by omega
  have hxe : A.length - 1 = r + L := by omega
  have hr2 : par A 2 (r + L) = some r := by rw [← hxe]; exact hr2'
  have hq : par A 0 (r + L) = some q := by rw [← hxe]; exact hq0
  have hxb : col A (r + L) = bump A q := by rw [← hxe]; exact hxb0
  have hA0 : Anc0 A r (r + L) := anc0_of_par A 2 r _ hr2
  obtain ⟨he2r, h1lt⟩ := par2_facts hX.z2 (show r + L < A.length by omega) hr2
  have hqr : q ≠ r := by
    intro e
    have := e1_of_col (show col A (r + L) = (entry A 0 q + 1, entry A 1 q, 1) from hxb)
    rw [e] at this; omega
  -- the expansion
  set d0 := entry A 0 (r + L) - entry A 0 r with hd0def
  set d1 := entry A 1 (r + L) - entry A 1 r with hd1def
  have hlen2 : 2 ≤ A.length := by omega
  have hzT : ¬ (TRIO.entry A 0 (A.length - 1) = 0 ∧ TRIO.entry A 1 (A.length - 1) = 0 ∧
      TRIO.entry A 2 (A.length - 1) = 0) := fun h => hz ((col_zero_iff A _).mpr h)
  have hexp : ∀ m, expand A m = TRIO.gexp A r L d0 d1 m := by
    intro m
    have h := expand_eq_gexp A m hlen2 hzT (by rw [hsrow, show A.length - 1 = r + L by omega]; exact hr2)
    rw [hsrow, show A.length - 1 = r + L by omega] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  rw [hexp (k + 2)] at hCN hRN
  have hlN : (TRIO.gexp A r L d0 d1 (k + 2)).length = r + (k + 2) * L := TRIO.gexp_length hlen
  have hkL : 2 * L ≤ (k + 2) * L := Nat.mul_le_mul_right L (by omega)
  -- the invariant and `Good3`
  obtain ⟨ρ0, rk0, I0⟩ := hInv A hAs hS hE
  have C0 := ctx3 hDV hF hAs hS hE I0
  have IW : Inv3W A ρ0 rk0 := coreW C0.S C0.I
  have hag0 := agree_of_cons I0.cons hC I0.rank
  have hGA := hG A ρ rkA hAs hS hE hC hRA
  have hGood : ∀ m, 1 ≤ m → ∀ τ, Cons (TRIO.gexp A r L d0 d1 m) τ → Good3 (TRIO.gexp A r L d0 d1 m) τ := by
    intro m hm τ hτ
    obtain ⟨rk', hR'⟩ := rk_expand_t2 hX hJ hz hsrow I0.rank m hm
    rw [hexp m] at hR'
    have hNs : Std (TRIO.gexp A r L d0 d1 m) := by rw [← hexp m]; exact Std.exp _ hAs
    have hNne : TRIO.gexp A r L d0 d1 m ≠ [] := by
      intro h
      have hl : (TRIO.gexp A r L d0 d1 m).length = r + m * L := TRIO.gexp_length hlen
      rw [h] at hl
      have : L ≤ m * L := Nat.le_mul_of_pos_left L (by omega)
      simp at hl; omega
    exact hG _ τ rk' hNs (ne_SRO_of_rk hR') hNne hτ hR'
  have hGN := hGood (k + 2) (by omega) σ hCN
  have hrA : r < A.length := by omega
  have hpq : par A 0 q = some r := par0_q_t2 hAs hS IW hlen hr2 hq hqr
  have hrq : r < q := par_lt A 0 _ _ hpq
  -- the sub-class
  have hr1e : r1 = r := Option.some.inj (hr1'.symm.trans hr2')
  have hq1e : q1 = q := Option.some.inj (hq1'.symm.trans hq0)
  rw [hr1e, hq1e] at hncl1
  have hun : upg A (r + L - 1) = none := by
    rw [← hxe]; exact hun'
  have hqx : q < r + L := par_lt A 0 _ _ hq
  -- the value of `r` in `N`
  have hR5 := AQS.seedVFResV3R5_of_R21 hSib C0 hz hsrow (hBXU2 A ρ0 rk0 C0 hz hsrow)
    (hSC A ρ0 rk0 C0 hz hsrow) (hQNd A ρ0 rk0 C0 hz hsrow) (hVF21 A ρ0 rk0 C0 hz hsrow)
  have hRes : CRel A ρ0 r L q :=
    cRel_of hAs hS IW hlen hr2 hq hqr hun (hR5.pf.C1 r L q hlen hr2 hq hqr hncl1 hun)
  obtain ⟨hC0, hR0, hG0, -⟩ := t2_drop_ctxV3 IW (C0.drop (by omega)) hlen
  have hval := seed_r_value_CV3 hAs hS IW C0 hz hsrow hlen hr2 hq hqr hncl1 hRes hC0 hR0 (k + 2)
    (by omega) (fun m h1 _ τ hτ => hGood m h1 τ hτ) σ hCN (hGN.ot_o q (by rw [hlN]; omega))
    (cl_vals hCN hGN (by rw [hlN]; omega)).2
  rw [show k + 2 - 1 = k + 1 by omega] at hval
  obtain ⟨hXz, hXs, hst⟩ := hStar A ρ0 rk0 C0 hz hsrow r L q hlen hr2 hq hqr hncl1 hun
  have hoA : ρ0.o r = psi (ρ0.v r) (argT A ρ0 r) z := o_cl_eq IW.cons IW.good hrA
  -- `sh^k(X₁) < sh^{k+1}(X₁)`
  have hVot : isOT (ρ0.v r) = true := IW.good.ot_v r hrA
  have hrT : r < (A.take (r + L)).length := by rw [List.length_take]; omega
  have hX1ot : isOT (t2X1 A r L (drop1 A (r + L) rk0)) = true := by
    have h := hG0.ot_o r hrT
    rw [o_cl_eq hC0 hG0 hrT] at h
    exact isOT_arg h
  have hstr := (shIt_lt hVot (qnS_ot IW hrA L q) (qnS_gt A ρ0 r L q) hX1ot
    (c1_strict_holds hAs hS IW C0 hlen hr2 hq hqr hncl1 hun _ hC0) k).2
  have hoA' : ρ.o r = psi (ρ.v r) (argT A ρ0 r) z := by
    rw [← (hag0 r hrA).1, ← (hag0 r hrA).2]; exact hoA
  refine ⟨?_, argT A ρ0 r, hoA', hXz, hXs⟩
  rw [← (hag0 r hrA).1, hoA, hval, fsD_psi hXz hXs]
  exact psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, lt_of_le_of_lt (hst _ hC0 k) hstr⟩)

open Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G in
/-- **`HCntRoot2` on the sub-class C of class bump** from the statement `BumpC1Star` about `A` and `A.take x`
(C1), the base of C2, and the order residuals. -/
theorem hCntRoot2BumpC_of_star (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib : HSibColV2)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hStar : BumpC1Star) (hC2 : BumpBase SubC2) : HCntRoot2BumpC := by
  intro A hAs hS hE hz ht hcls hsub
  by_cases hun : upg A (A.length - 1 - 1) = none
  · exact hCntRoot2Bump_of_base hDV hF hBXU2 hInv
      (base_c1 hDV hF hBXU2 hSib hVF21 hQNd hSC hInv hStar) A hAs hS hE hz ht hcls ⟨hsub, hun⟩
  · exact hCntRoot2Bump_of_base hDV hF hBXU2 hInv hC2 A hAs hS hE hz ht hcls ⟨hsub, hun⟩

end Ytosk.ALbB

#print axioms Ytosk.ALbB.base_c1
#print axioms Ytosk.ALbB.hCntRoot2BumpC_of_star
