/-
**lb-t2-bump: `HCntRoot2` on class bump, sub-class qn (2026-11-15, agent LbB).**

Class bump (`ClsBump A`): the last column `x` is the bump child of `q = P_0(x)`. For a standard `A` this is
`q ≠ r` (`r = P_2(x)`), and then `P_0(q) = r` (`par0_q_t2`). Two sub-classes:
- qn: `q` is the last counted child of `r` (`∃ Lc, CL A r = Lc ++ [q]`),
- C: it is not (`q` is an upgrade target and topped in `A`).

The base call is `(o, r)`. The calls `(v, q)` and `(o, q)` change, but the lower bound fails there for `k ≥ 2`.

- `depX_of_depS_SR` : the closure of the seed `o(r)` (`DepS M (SR r)`) is `DepX M r`.
- `t2_engine_bump` : the engine `lb_engine_chain'` (V3ALbESet) on the calls before `r + 1` that depend on `o(r)`,
  base `Bo = {r}`. The frames before `r` are those of `M` (`children_N2g`, `topped_N2g`, `isUpg_topped_take`,
  `upgN_eq`), outside the set the values are those of `M` (`agree_gexp`, `vr_N`), the shapes are `oShapeD_r`,
  `vShape_r` (V3ALbBShape).
- `hCntRoot2BumpQn_of` : `HCntRoot2` on the sub-class qn, from `HDropV3`, `HFrameV3`, `Inv3V3` of every
  standard matrix, `T2BelowAtV3U2` (upper bound at the base) and `HCanon` (the field `unc` of `QNRel`).
- `hCntRoot2Bump_of` : `HCntRoot2` on class bump from the same and the sub-class C (`HCntRoot2BumpC`, open).
-/
import Ytosk.V3ALbBShape

namespace Ytosk.ALbB
open T Classical Ytosk Ytosk.LB Ytosk.ALbE Ytosk.WfQrL1 Ytosk.WfQrL10
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The closure of the seed `o(r)` is the set of calls that depend on `o(r)`. -/
theorem depX_of_depS_SR {M : Mat} {r : Nat} : ∀ {b : Bool} {i : Nat}, DepS M (SR r) b i → DepX M r b i := by
  intro b i h
  induction h with
  | seed hs =>
    obtain ⟨rfl, rfl⟩ := hs
    exact DepX.leaf
  | ochild hc hb hu _ ih => exact DepX.ochild hc hb hu ih
  | ov _ ih => exact DepX.ov ih
  | vpar h1 hp _ ih => exact DepX.vpar h1 hp ih
  | vupg h1 h2 hu _ ih => exact DepX.vupg h1 h2 hu ih
  | vbump h1 h2 hj hjb hk _ ih => exact DepX.vbump h1 h2 hj hjb hk ih

section
variable {M : Mat} {r L q d0 d1 n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hA : Anc0 M r (r + L)) (hq : par M 0 (r + L) = some q)
  (hd0e : entry M 0 (r + L) = entry M 0 r + d0) (hn : 2 ≤ n)
  (he2r : entry M 2 r = 0) (hrq : r < q)
include hlen hL hA hq hd0e hn he2r hrq

/-- **The sandwich at the calls before `r` that depend on `o(r)`** (`t = 2`, `q ≠ r`), from the sandwich at the
base `(o, r)`; the other calls before `r` keep their values. -/
theorem t2_engine_bump (hUM : UAT M) (hUN : UAT (TRIO.gexp M r L d0 d1 n))
    (hR0' : R0P (M.take (r + 1))) (hZ2' : Z2 (M.take (r + 1))) (hSD' : SibDec (M.take (r + 1)))
    (hZ1' : Z1C (M.take (r + 1))) (hUAT' : UAT (M.take (r + 1))) (hUAB' : UAB (M.take (r + 1)))
    {g : Nat} (hg : par M 0 r = some g)
    {ρ σ : Valn} {rkM rkN : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    (hCN : Cons (TRIO.gexp M r L d0 d1 n) σ) (hGN : Good3 (TRIO.gexp M r L d0 d1 n) σ)
    (hRN : Rk (TRIO.gexp M r L d0 d1 n) rkN)
    {η : T} (hBase : RO η (ρ.o r) (σ.o r)) (hrArg : ∀ s, ρ.o r ≠ psi s z z) (hvr : σ.v r = ρ.v r) :
    ∀ c, c < r → (DepX M r true c → RO η (ρ.o c) (σ.o c)) ∧ (¬ DepX M r true c → σ.o c = ρ.o c) := by
  set N := TRIO.gexp M r L d0 d1 n with hN
  have hlN : N.length = r + n * L := TRIO.gexp_length hlen
  have hnL2 : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  have hm1 : 1 ≤ n := by omega
  have hqx := par_lt M 0 _ _ hq
  have hrM : r + 1 < M.length := by omega
  have hchle : ∀ i c, i < r → c ∈ children M i → c ≤ r :=
    fun i c hi hc => children_le_r hlen hL hA hi hc
  have hoff := agree_gexp hlen hL hA hd0e hm1 he2r hUM hUN hC hCN hRN
  have hT : N.take (r + L) = M.take (r + L) := gexp_take_x hlen hm1
  have hbumpN : ∀ i, i < r + L → bump N i = bump M i := fun i hi => by
    unfold bump; rw [entry_gexp_pre hlen hm1 0 hi, entry_gexp_pre hlen hm1 1 hi]
  have hnvr : ¬ DepX M r false r := fun h => by
    have h1 := (WfQnL4.depX_rk hRM (show r < M.length by omega) h).2
    have h2 := (hRM r (by omega)).1
    omega
  -- counting before `r` is the same in `N` and `M`
  have hcnt : ∀ i c, i < r → c ∈ children M i → (Counted N i c ↔ Counted M i c) := by
    intro i c hi hc
    have hcr := hchle i c hi hc
    have htop : topped N c = topped M c :=
      topped_N2g hlen hL hA hq hd0e hn (by omega) (by omega)
    by_cases ht : topped M c = true
    · have hiu : isUpg N c = isUpg M c :=
        isUpg_topped_take (by omega) (by omega) hT hUM hUN (by omega) (by rw [htop]; exact ht) ht
      unfold Counted
      rw [col_gexp_pre hlen hm1 (by omega), hbumpN i (by omega), hiu, htop]
    · have htf : topped M c = false := by simpa using ht
      unfold Counted
      rw [col_gexp_pre hlen hm1 (by omega), hbumpN i (by omega), htop, htf]
      simp
  have key := lb_engine_chain' (η := η) (σ := σ) (D := DX M r (r + 1)) (E := DX M r (r + 1))
    (Bo := fun i => i = r) (Bv := fun _ => False) hC hG hRM (show r + 1 ≤ M.length by omega)
    (fun _ _ h => h.2)
    (by
      -- hOffO
      intro i hi h
      rcases Nat.lt_or_ge i r with hir | hir
      · exact (hoff i hir).1 (fun hS => h ⟨depX_of_depS_SR hS, hi⟩)
      · exfalso
        have : i = r := by omega
        rw [this] at h; exact h ⟨DepX.leaf, by omega⟩)
    (by
      -- hOffV
      intro i hi h
      rcases Nat.lt_or_ge i r with hir | hir
      · exact (hoff i hir).2 (fun hS => h ⟨depX_of_depS_SR hS, hi⟩)
      · have : i = r := by omega
        rw [this]; exact hvr)
    (by intro i hi; rw [hi]; exact hBase)
    (by intro i h; exact h.elim)
    (by
      -- hEo
      intro i hi hB
      have hir : i < r := by have := hi.2; omega
      have hiN : i < N.length := by omega
      rw [(hCN i hiN).1]
      unfold oRhs
      rw [children_N2g hlen hL hA hq hd0e hn (show i < r + L by omega)]
      congr 3
      apply List.map_congr_left
      intro c hc
      exact cnt_eq_of (hcnt i c hir hc) rfl)
    (by
      -- hEv
      intro i hi _
      have hir : i < r := by
        have := hi.2
        rcases Nat.lt_or_ge i r with h | h
        · exact h
        · exfalso
          have : i = r := by omega
          rw [this] at hi; exact hnvr hi.1
      have hiN : i < N.length := by omega
      have hi' : i < r + L := by omega
      rw [(hCN i hiN).2]
      apply vRhs_eq_of (entry_gexp_pre hlen hm1 1 hi') (entry_gexp_pre hlen hm1 2 hi')
      · intro _; rw [par_gexp_pre hlen hm1 1 hi']
      · intro _ _
        rw [upgN_eq hlen hL hA hq hd0e hn he2r hi' (fun h => by omega)]
      · intro _ _
        rw [children_N2g hlen hL hA hq hd0e hn hi']
        congr 2
        apply List.map_congr_left
        intro j hj
        have hjr := hchle i j hir hj
        apply bumpTerm_eq_of
        · rw [col_gexp_pre hlen hm1 (by omega), hbumpN i hi']
        · intro hjb
          have hjne : j ≠ r := by
            intro e
            have := e2_of_col (show col M j = (entry M 0 i + 1, entry M 1 i, 1) from hjb)
            rw [e] at this; omega
          rw [children_N2g hlen hL hA hq hd0e hn (show j < r + L by omega)])
    (by
      -- hOS
      intro i hi hB
      have hir : i < r := by have := hi.2; omega
      exact oShapeS_of_oShapeD hi.2
        (oShapeD_r hrM he2r hchle hRM hR0' hZ2' hSD' hZ1' hUAT' hUAB' hg hir hi.1)
        (fun c hc _ => by have := hchle i c hir hc; omega))
    (by
      -- hVS
      intro i hi _
      have hir : i < r := by
        have := hi.2
        rcases Nat.lt_or_ge i r with h | h
        · exact h
        · exfalso
          have : i = r := by omega
          rw [this] at hi; exact hnvr hi.1
      refine vShapeS_of_vShape
        (vShape_r hrM he2r hchle hRM hR0' hZ2' hSD' hZ1' hUAT' hUAB' hg hir hi.1) ?_ ?_
      · intro k hu _
        have := upg_le hu; omega
      · intro j hj hjb k hk _
        have hjr := hchle i j hir hj
        have hjne : j ≠ r := by
          intro e
          have := e2_of_col (show col M j = (entry M 0 i + 1, entry M 1 i, 1) from hjb)
          rw [e] at this; omega
        have := hchle j k (by omega) hk
        omega)
    (fun i hi => single_o hCN hGN (by have := hi.2; omega))
    (fun i hi => hGN.ot_v i (by have := hi.2; omega))
    (by
      -- hLeaf
      intro i Lc c R hi hB hv hch hc
      right; right
      intro s hs
      rw [hc] at hs
      exact absurd hs (hrArg s))
  intro c hc
  refine ⟨fun hd => key.1 c ⟨hd, by omega⟩, fun hd => ?_⟩
  exact (hoff c hc).1 (fun hS => hd (depX_of_depS_SR hS))

end

/-! ## The class and the class theorem -/

/-- **Class bump**: the last column is the bump child of its row-0 parent. -/
def ClsBump (A : Mat) : Prop :=
  ∃ q, par A 0 (A.length - 1) = some q ∧ col A (A.length - 1) = bump A q

/-- Sub-class qn of class bump: `q = P_0(x)` is the last counted child of the bad root `r = P_2(x)`. -/
def SubQn (A : Mat) : Prop :=
  ∀ r q, par A 2 (A.length - 1) = some r → par A 0 (A.length - 1) = some q → ∃ Lc, CL A r = Lc ++ [q]

/-- Sub-class C of class bump: `q` is not the last counted child of `r`. -/
def SubC (A : Mat) : Prop :=
  ∃ r q, par A 2 (A.length - 1) = some r ∧ par A 0 (A.length - 1) = some q ∧ ¬ ∃ Lc, CL A r = Lc ++ [q]

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 in
/-- **`HCntRoot2` restricted to class bump.** -/
def HCntRoot2Bump : Prop :=
  ∀ A, Std A → A ≠ SRO → A ≠ [] → col A (A.length - 1) ≠ (0, 0, 0) → lastTy A = 2 → ClsBump A →
    ∀ tA, Val A tA → ∀ a b, SuccAt a b tA → ∀ ρA rkA, Cons A ρA → Rk A rkA →
    ∀ k σ rk, Cons (expand A (k + 2)) σ → Rk (expand A (k + 2)) rk →
    ∀ Rt, Anc0 A Rt (A.length - 1) → col A Rt = (0, 0, 0) →
      (∀ j, Rt < j → j ≤ A.length - 1 → entry A 0 j ≠ 0) →
      fsD (ρA.o Rt) (natT k) ≤ σ.o Rt

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 in
/-- **`HCntRoot2` restricted to the sub-class qn of class bump.** -/
def HCntRoot2BumpQn : Prop :=
  ∀ A, Std A → A ≠ SRO → A ≠ [] → col A (A.length - 1) ≠ (0, 0, 0) → lastTy A = 2 → ClsBump A →
    SubQn A →
    ∀ tA, Val A tA → ∀ a b, SuccAt a b tA → ∀ ρA rkA, Cons A ρA → Rk A rkA →
    ∀ k σ rk, Cons (expand A (k + 2)) σ → Rk (expand A (k + 2)) rk →
    ∀ Rt, Anc0 A Rt (A.length - 1) → col A Rt = (0, 0, 0) →
      (∀ j, Rt < j → j ≤ A.length - 1 → entry A 0 j ≠ 0) →
      fsD (ρA.o Rt) (natT k) ≤ σ.o Rt

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 in
/-- **`HCntRoot2` restricted to the sub-class C of class bump** (open). -/
def HCntRoot2BumpC : Prop :=
  ∀ A, Std A → A ≠ SRO → A ≠ [] → col A (A.length - 1) ≠ (0, 0, 0) → lastTy A = 2 → ClsBump A →
    SubC A →
    ∀ tA, Val A tA → ∀ a b, SuccAt a b tA → ∀ ρA rkA, Cons A ρA → Rk A rkA →
    ∀ k σ rk, Cons (expand A (k + 2)) σ → Rk (expand A (k + 2)) rk →
    ∀ Rt, Anc0 A Rt (A.length - 1) → col A Rt = (0, 0, 0) →
      (∀ j, Rt < j → j ≤ A.length - 1 → entry A 0 j ≠ 0) →
      fsD (ρA.o Rt) (natT k) ≤ σ.o Rt

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 Ytosk.V3Main Ytosk.V3Main.SeedPF
  Ytosk.WfExQ1 Ytosk.WfExQ2 in
/-- **`HCntRoot2` on the sub-class qn of class bump**, from the order residuals: `HDropV3`, `HFrameV3`, `Inv3V3`
of every standard matrix, `T2BelowAtV3U2` (the seed field: the upper bound at the base `(o, r)`) and `HCanon`
(the field `unc` of `QNRel`, used by the value of `o_{A[n]}(r)`). -/
theorem hCntRoot2BumpQn_of (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hCan : HCanon)
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk) : HCntRoot2BumpQn := by
  have hG : HGood3 := fun M ρ rk hM hS hne hC hR => by
    obtain ⟨σ, rkS, I⟩ := hInv M hM hS hne
    exact good3_congr I.good (agree_of_cons I.cons hC I.rank)
  intro A hAs hS hE hz ht hcls hsub tA _ a b _ ρ rkA hC hRA k σ rk hCN hRN Rt hRA0 hR0 _
  obtain ⟨q, hq0, hxb0⟩ := hcls
  have S := sInv_std hAs hS
  obtain ⟨hX, hJ⟩ := sInvXJ_std hAs hS
  have hpos : 0 < A.length := List.length_pos_of_ne_nil hE
  obtain ⟨r, hr0⟩ := parLast_of S.e00 S.r01 S.r12 hz
  have hsrow : TRIO.srow A (A.length - 1) = 2 := by rw [← WfCofH1.lastTy_eq]; exact ht
  have hr2' : par A 2 (A.length - 1) = some r := by rw [hsrow] at hr0; exact hr0
  obtain ⟨Lc, hCLM⟩ := hsub r q hr2' hq0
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
  have hRes : QNRel A ρ0 r L q Lc :=
    qnRel_of hAs hS IW C0 hlen hr2 hq hqr hCLM
      ⟨SibConsumer.qnUncRes_of_canonical hAs hS IW hlen hr2 hq hqr hCLM
          (hCan A ρ0 rk0 hAs hS IW.cons IW.rank IW.good),
        (qnRelR3_holds hAs hS IW C0 hlen hr2 hq hqr hCLM).base⟩
  obtain ⟨hlt, X, hoX, hXz, hXs⟩ := base_qn hAs hS IW C0 hz hsrow hlen hr2 hq hqr hCLM hRes hGood hCN
  rw [(hag0 r hrA).1] at hlt hoX
  rw [(hag0 r hrA).2] at hoX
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

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 Ytosk.V3Main Ytosk.V3Main.SeedPF
  Ytosk.WfExQ1 Ytosk.WfExQ2 in
/-- **`HCntRoot2` on class bump** from the sub-class qn and the sub-class C. -/
theorem hCntRoot2Bump_of_sub (hQ : HCntRoot2BumpQn) (hC : HCntRoot2BumpC) : HCntRoot2Bump := by
  intro A hAs hS hE hz ht hcls
  by_cases hsub : SubQn A
  · exact hQ A hAs hS hE hz ht hcls hsub
  · apply hC A hAs hS hE hz ht hcls
    unfold SubQn at hsub
    by_contra hn
    apply hsub
    intro r q hr hq
    by_contra hcl
    exact hn ⟨r, q, hr, hq, hcl⟩

open Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 in
/-- **`HCntRoot2` on class bump**, from the order residuals and the sub-class C. -/
theorem hCntRoot2Bump_of (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hCan : HCanon)
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hC : HCntRoot2BumpC) : HCntRoot2Bump :=
  hCntRoot2Bump_of_sub (hCntRoot2BumpQn_of hDV hF hBXU2 hCan hInv) hC

end Ytosk.ALbB

#print axioms Ytosk.ALbB.t2_engine_bump
#print axioms Ytosk.ALbB.hCntRoot2BumpQn_of
#print axioms Ytosk.ALbB.hCntRoot2Bump_of
