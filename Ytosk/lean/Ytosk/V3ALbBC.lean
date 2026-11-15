/-
**lb-t2-bump: `HCntRoot2` on class bump from the relation at the base `(o, r)` (2026-11-15, agent LbB).**

The chain above the base is the same in every sub-class of class bump: the calls before `r` that depend on `o(r)`
(`t2_engine_bump`, V3ALbBMain). Here the class theorem is stated with the base as a hypothesis:

- `BumpBase Sub` : on the matrices of class bump with `Sub A`: `fsD(o_A(r), k) < o_{A[k+2]}(r)` and
  `o_A(r) = ψ_{v(r)}(X)` with `X ≠ 0` not a successor (`r = P_2(x)`).
- `hCntRoot2Bump_of_base` : `BumpBase Sub` and the order residuals (`HDropV3`, `HFrameV3`, `T2BelowAtV3U2`, `Inv3V3` of
  every standard matrix) give `HCntRoot2` on class bump with `Sub`.
- `hCntRoot2BumpC_of` : the sub-class C from its base `BumpBase SubC` (open; measured, see the README of
  agents/eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/bump-c).
-/
import Ytosk.V3ALbBMain

namespace Ytosk.ALbB
open T Classical Ytosk Ytosk.LB Ytosk.ALbE Ytosk.WfQrL1 Ytosk.WfQrL10
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 in
/-- **The relation at the base `(o, r)`** on the matrices of class bump with `Sub`: the strict lower bound and the
form of the old value. -/
def BumpBase (Sub : Mat → Prop) : Prop :=
  ∀ A, Std A → A ≠ SRO → A ≠ [] → col A (A.length - 1) ≠ (0, 0, 0) → lastTy A = 2 → ClsBump A → Sub A →
    ∀ ρ rkA, Cons A ρ → Rk A rkA → ∀ k σ rk, Cons (expand A (k + 2)) σ → Rk (expand A (k + 2)) rk →
    ∀ r, par A 2 (A.length - 1) = some r →
      fsD (ρ.o r) (natT k) < σ.o r ∧ ∃ X, ρ.o r = psi (ρ.v r) X z ∧ X ≠ z ∧ isSucc X = false

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 in
/-- **`HCntRoot2` restricted to class bump with `Sub`.** -/
def HCntRoot2BumpSub (Sub : Mat → Prop) : Prop :=
  ∀ A, Std A → A ≠ SRO → A ≠ [] → col A (A.length - 1) ≠ (0, 0, 0) → lastTy A = 2 → ClsBump A →
    Sub A →
    ∀ tA, Val A tA → ∀ a b, SuccAt a b tA → ∀ ρA rkA, Cons A ρA → Rk A rkA →
    ∀ k σ rk, Cons (expand A (k + 2)) σ → Rk (expand A (k + 2)) rk →
    ∀ Rt, Anc0 A Rt (A.length - 1) → col A Rt = (0, 0, 0) →
      (∀ j, Rt < j → j ≤ A.length - 1 → entry A 0 j ≠ 0) →
      fsD (ρA.o Rt) (natT k) ≤ σ.o Rt

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 Ytosk.V3Main Ytosk.V3Main.SeedPF
  Ytosk.WfExQ1 Ytosk.WfExQ2 in
/-- **`HCntRoot2` on class bump with `Sub`**, from the relation at the base `(o, r)` and the order residuals. -/
theorem hCntRoot2Bump_of_base {Sub : Mat → Prop} (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hBaseH : BumpBase Sub) : HCntRoot2BumpSub Sub := by
  have hG : HGood3 := fun M ρ rk hM hS hne hC hR => by
    obtain ⟨σ, rkS, I⟩ := hInv M hM hS hne
    exact good3_congr I.good (agree_of_cons I.cons hC I.rank)
  intro A hAs hS hE hz ht hcls hsub tA _ a b _ ρ rkA hC hRA k σ rk hCN hRN Rt hRA0 hR0 _
  obtain ⟨q, hq0, hxb0⟩ := hcls
  have hCNe := hCN
  have hRNe := hRN
  have S := sInv_std hAs hS
  obtain ⟨hX, hJ⟩ := sInvXJ_std hAs hS
  have hpos : 0 < A.length := List.length_pos_of_ne_nil hE
  obtain ⟨r, hr0⟩ := parLast_of S.e00 S.r01 S.r12 hz
  have hsrow : TRIO.srow A (A.length - 1) = 2 := by rw [← WfCofH1.lastTy_eq]; exact ht
  have hr2' : par A 2 (A.length - 1) = some r := by rw [hsrow] at hr0; exact hr0
  have hrx : r < A.length - 1 := par_lt A 2 _ r hr2'
  obtain ⟨L, hLd⟩ : ∃ L, L = A.length - 1 - r := ⟨_, rfl⟩
  have hlen : r + L + 1 = A.length := by omega
  have hL : 0 < L := by omega
  have hxe : A.length - 1 = r + L := by omega
  have hr2 : par A 2 (r + L) = some r := by rw [← hxe]; exact hr2'
  have hq : par A 0 (r + L) = some q := by rw [← hxe]; exact hq0
  have hxb : col A (r + L) = bump A q := by rw [← hxe]; exact hxb0
  have hRA0' : Anc0 A Rt (r + L) := by rw [← hxe]; exact hRA0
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
  -- the base: lower bound
  obtain ⟨hlt, X, hoX, hXz, hXs⟩ :=
    hBaseH A hAs hS hE hz ht ⟨q, hq0, hxb0⟩ hsub ρ rkA hC hRA k σ rk hCNe hRNe r hr2'
  -- `Rt` is at or before `r`
  have hRt0 : entry A 0 Rt = 0 := by
    have : entry A 0 Rt = (col A Rt).1 := rfl
    rw [this, hR0]
  have hRtr : Anc0 A Rt r := by
    rcases anc0_total hRA0' hA0 with h | h
    · exact h
    · by_cases hne : r = Rt
      · rw [hne]; exact Anc0.refl _
      · have := anc0_e0_lt h hne
        omega
  rcases Nat.eq_or_lt_of_le hRtr.le with hRe | hRlt
  · rw [hRe]; exact le_of_lt hlt
  -- the base: upper bound, from the seed field of `T2BelowAtV3U2`
  have hB := hBXU2 A ρ0 rk0 C0 hz hsrow r L hlen hr2 (k + 2) (by omega)
    (fun m h1 _ τ hτ => hGood m h1 τ hτ) σ hCN (fun b j _ hj => by
      cases b
      · exact hGN.ot_v j hj
      · exact hGN.ot_o j hj)
  have hUB : σ.o r ≤ ρ.o r := by
    have h := (hB.2.1 r (Or.inr ⟨q, hq, hqr, hpq⟩)).1.1
    rw [(hag0 r hrA).1] at h
    exact le_of_lt h
  have hBase : RO (natT k) (ρ.o r) (σ.o r) := by
    obtain ⟨_, s', y', hs'⟩ := single_o hCN hGN (show r < (TRIO.gexp A r L d0 d1 (k + 2)).length by omega)
    refine ⟨ρ.v r, X, s', y', hoX, hs', hGA.ot_o r hrA, hGN.ot_o r (by omega), hXs, ?_,
      le_of_lt hlt, hUB, Or.inr hlt⟩
    rw [hoX]; intro h1; unfold one at h1
    obtain ⟨-, h2, -⟩ := T.psi.inj h1
    exact hXz h2
  have hrArg : ∀ s, ρ.o r ≠ psi s z z := by
    intro s hs
    rw [hoX] at hs
    obtain ⟨-, h2, -⟩ := T.psi.inj hs
    exact hXz h2
  -- structure
  have he0lt := anc0_e0_lt hA0 (by omega)
  have hd0e : entry A 0 (r + L) = entry A 0 r + d0 := by omega
  have hd1e : entry A 1 (r + L) = entry A 1 r + d1 := by omega
  have hUN : UAT (TRIO.gexp A r L d0 d1 (k + 2)) := by
    rw [← hexp (k + 2)]; exact (sInvX_expand hX (k + 2)).toSInv.uat
  have hr1 : par A 1 (r + L) = some r := par1_x_r (by omega) IW.z2 IW.z1 hr2
  have hqb : ∀ i, par A 0 q = some i → col A q ≠ bump A i := by
    intro i hi hb
    rw [hpq] at hi; cases hi
    have := e2_of_col (show col A q = (entry A 0 r + 1, entry A 1 r, 1) from hb)
    have h1 := e1_of_col (show col A q = (entry A 0 r + 1, entry A 1 r, 1) from hb)
    have h2 := e1_of_col (show col A (r + L) = (entry A 0 q + 1, entry A 1 q, 1) from hxb)
    omega
  have hvr : σ.v r = ρ.v r :=
    vr_N hlen hL hA0 hq hd0e (show 2 ≤ k + 2 by omega) hd1e he2r h1lt hqb hr1 S.uat hUN hC hCN hRN
  -- the prefix `A.take (r + 1)`
  have hStd' : Std (A.take (r + 1)) := std_take hAs (r + 1) (by omega)
  have hRk' : Rk (A.take (r + 1)) rk0 := (C0.pre (r + 1) (by omega) (by omega)).rank
  have S' := sInv_std hStd' (ne_SRO_of_rk hRk')
  obtain ⟨g, hg⟩ := par0_of_anc hRtr (by omega)
  have hE := t2_engine_bump hlen hL hA0 hq hd0e (show 2 ≤ k + 2 by omega) he2r hrq S.uat hUN
    S'.r0p S'.z2 S'.sibDec S'.z1c S'.uat S'.uab hg hC hGA hRA hCN hGN hRN hBase hrArg hvr Rt hRlt
  by_cases hD : DepX A r true Rt
  · exact ro_lb (hE.1 hD)
  · rw [hE.2 hD]; exact fsD_natT_le k _

open Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 in
/-- **`HCntRoot2` on the sub-class C of class bump**, from the relation at its base and the order residuals. -/
theorem hCntRoot2BumpC_of (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hB : BumpBase SubC) : HCntRoot2BumpC :=
  hCntRoot2Bump_of_base hDV hF hBXU2 hInv hB

open Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 in
/-- **`HCntRoot2` on class bump**, from the order residuals and the base of the sub-class C. -/
theorem hCntRoot2Bump_of_baseC (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hCan : HCanon)
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hB : BumpBase SubC) : HCntRoot2Bump :=
  hCntRoot2Bump_of hDV hF hBXU2 hCan hInv (hCntRoot2BumpC_of hDV hF hBXU2 hInv hB)

end Ytosk.ALbB

#print axioms Ytosk.ALbB.hCntRoot2Bump_of_base
#print axioms Ytosk.ALbB.hCntRoot2BumpC_of
#print axioms Ytosk.ALbB.hCntRoot2Bump_of_baseC
