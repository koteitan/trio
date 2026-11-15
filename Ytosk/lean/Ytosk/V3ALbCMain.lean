/-
**t = 2, class cnt: `HCntRoot2` restricted to the class (2026-11-15, agent LbC).**

Class cnt (`ClsCnt A`): the last column `x` is not the bump child of its parent, and no column upgrades to `x`.
The three classes of tmp/claude/t2base.py are: bump (`col x = bump q`), then upg (`upg(x − 1) = x`), otherwise
cnt; `clsCnt_of_not` shows that the complement of the first two is `ClsCnt`.

- `t2_engine_cnt` : `lb_engine_gen` with scope `X = x`, base `Bo = {r}`, no `v` base. The frames before `x` are
  those of `M` (V3T2M: `children_N2`, `counted_N2`, `t2_off`), the shapes are `hOS_t1X`, `dv_shapeX`.
- `hCntRoot2Cnt_of` : `HCntRoot2Cnt` from `HDropV3`, `HFrameV3`, `Inv3V3` of every standard matrix, and
  `T2BelowAtV3U2` (its seed field gives the upper bound `o_N(r) ≤ o_M(r)` at the base).
  In class cnt, `q = P_0(x) = r` (`t2_qn_struct`). The lower bound at the base is `base_cnt` (V3ALbCBase).
-/
import Ytosk.V3ALbCBase

namespace Ytosk.ALbC
open T Classical Ytosk Ytosk.LB Ytosk.WfQrL1
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
variable {M : Mat} {r L d0 d1 n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hp : par M 0 (r + L) = some r) (hd0e : entry M 0 (r + L) = entry M 0 r + d0) (hn2 : 2 ≤ n)
  (hXu : ∀ i, upg M i ≠ some (r + L)) (hXb : col M (r + L) ≠ bump M r)
  (hrb : ∀ p, par M 0 r = some p → col M r ≠ bump M p)
  (he2r : entry M 2 r = 0)
  (hIU : ∀ c, c < r + L → topped M c = true → isUpg (TRIO.gexp M r L d0 d1 n) c = isUpg M c)
include hlen hL hp hd0e hn2 hXu hXb hrb he2r hIU

/-- **The lower bound on the path above `x`** (`t = 2`, `q = r`, no upgrade into `x`), from the sandwich at
the base `(o, r)`. -/
theorem t2_engine_cnt (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M)
    (hUAB : UAB M) (hR12 : R12 M) (hBE : BumpE2 M)
    {ρ σ : Valn} {rkM rkN : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    (hCN : Cons (TRIO.gexp M r L d0 d1 n) σ) (hGN : Good3 (TRIO.gexp M r L d0 d1 n) σ)
    (hRN : Rk (TRIO.gexp M r L d0 d1 n) rkN)
    {η : T} (hBase : RO η (ρ.o r) (σ.o r)) (hrArg : ∀ s, ρ.o r ≠ psi s z z) :
    ∀ c, Anc0 M c (r + L) → c < r + L → fsD (ρ.o c) η ≤ σ.o c := by
  set N := TRIO.gexp M r L d0 d1 n with hN
  have hXbD : ∀ p, par M 0 (r + L) = some p → col M (r + L) ≠ bump M p := by
    intro p h'; rw [hp] at h'; cases h'; exact hXb
  have hx : r + L + 1 = M.length := hlen
  have hlN : N.length = r + n * L := TRIO.gexp_length hlen
  have hnL2 : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn2
  have hoff := t2_off hlen hL hp hd0e hn2 hXu hXb hrb he2r hIU hC hCN hRN
  have hiff : ∀ b i, i < r + L → (DepS M (fun b i => b = true ∧ i = r) b i ↔ DepX M (r + L) b i) :=
    fun b i hi => depS_iff_depX hlen hL hp hXu hXb hrb hi
  have hbumpN : ∀ i, i < r + L → bump N i = bump M i := fun i hi => by
    unfold bump; rw [entry_gexp_pre hlen (by omega) 0 hi, entry_gexp_pre hlen (by omega) 1 hi]
  have hcolx : ∀ i, col N (r + L) ≠ bump N i := by
    intro i h'
    have : entry N 2 (r + L) = (col N (r + L)).2.2 := rfl
    rw [h', (entry_xprime hlen hL hp hd0e (by omega) hn2).1, he2r] at this; simp [bump] at this
  have hupgN : ∀ i, i < r + L → upg N i = upg M i := by
    intro i hi
    rcases Nat.lt_or_ge (i + 1) (r + L) with h | h
    · exact upg_N2_pre hlen hL hp hd0e hn2 hXu hXb he2r h
    · have : i = r + L - 1 := by omega
      rw [this]; exact upg_N2_xm1 hlen hL hp hd0e (by omega) hn2 he2r (hXu _)
  -- the glue is the valuation of `N`
  have hτo : ∀ j, (glueQ M (r + L) ρ σ σ.o σ.v).o j = σ.o j := by
    intro j
    rcases Nat.lt_or_ge j (r + L) with hj | hj
    · by_cases hd : DepX M (r + L) true j
      · exact glueQ_o_dep hj hd
      · rw [glueQ_o_lt hj hd]
        exact ((hoff j hj).1 (fun h => hd ((hiff true j hj).mp h))).symm
    · exact glueQ_o_ge hj
  have hτv : ∀ j, (glueQ M (r + L) ρ σ σ.o σ.v).v j = σ.v j := by
    intro j
    rcases Nat.lt_or_ge j (r + L) with hj | hj
    · by_cases hd : DepX M (r + L) false j
      · exact glueQ_v_dep hj hd
      · rw [glueQ_v_lt hj hd]
        exact ((hoff j hj).2 (fun h => hd ((hiff false j hj).mp h))).symm
    · exact glueQ_v_ge hj
  have hxn : ∀ p, ((∃ t, par M 0 p = some t ∧ col M p = bump M t) ∨ isUpg M p = true) →
      p ≠ r + L := by
    intro p hp' e
    subst e
    rcases hp' with ⟨t, hpt, hb⟩ | hu
    · rw [hp] at hpt; cases hpt; exact hXb hb
    · rw [isUpg_x_false hXu] at hu; cases hu
  have hnvx : ¬ DepX M (r + L) false (r + L) := fun h => by
    have h1 := (WfQnL4.depX_rk hRM (show r + L < M.length by omega) h).2
    have h2 := (hRM (r + L) (by omega)).1
    omega
  intro c hcA hcx
  have hcD : DepX M (r + L) true c := dep_anc_xG hUAT hZ2 hR12 hBE hx hxn hcA
  have key := lb_engine_gen (η := η) (ρN := σ) hC hG hlen hRM rfl (X := r + L) (le_refl _)
    (Bo := fun i => i = r) (Bv := fun _ => False)
    (by
      -- hBo
      intro i hi
      rw [hi]; exact hBase)
    (by intro i h; exact h.elim)
    (by
      -- hEo
      intro i hi hB hd
      have hiN : i < N.length := by omega
      rw [(hCN i hiN).1]
      have e1 : oRhs M (glueQ M (r + L) ρ σ σ.o σ.v) i = oRhs M σ i :=
        oRhs_congr (hτv i) (fun c _ _ _ => hτo c)
      rw [e1]
      unfold oRhs
      rw [children_N2 hlen hL hp hd0e (by omega) hn2 hi]
      congr 3
      apply List.map_congr_left
      intro c' hc'
      have hcl := (mem_children hc').2
      have hcx' : c' < r + L := by
        by_contra h'
        have : c' = r + L := by omega
        have hpc := (mem_children_iff.mp hc').2
        rw [this, hp] at hpc; cases hpc
        exact hB rfl
      exact (cnt_eq_of (counted_N2 hlen hL hp hd0e hn2 hXu hXb he2r hIU hi hcx') rfl).symm)
    (by
      -- hEv
      intro i hi hB hd
      have hiN : i < N.length := by omega
      rw [(hCN i hiN).2]
      have e1 : vRhs M (glueQ M (r + L) ρ σ σ.o σ.v) i = vRhs M σ i :=
        vRhs_congr (fun m _ _ => hτv m) (fun k' _ _ _ => hτv k') (fun j _ _ _ _ k' _ => hτo k')
      rw [e1]
      symm
      apply vRhs_eq_of (entry_gexp_pre hlen (by omega) 1 hi) (entry_gexp_pre hlen (by omega) 2 hi)
      · intro _; rw [par_gexp_pre hlen (by omega) 1 hi]
      · intro _ _; rw [hupgN i hi]
      · intro _ _
        rw [children_N2 hlen hL hp hd0e (by omega) hn2 hi]
        congr 2
        apply List.map_congr_left
        intro j hj
        have hjl := (mem_children hj).2
        apply bumpTerm_eq_of
        · rcases Nat.lt_or_ge j (r + L) with h | h
          · rw [col_gexp_pre hlen (by omega) h, hbumpN i hi]
          · have : j = r + L := by omega
            have hxi : col M (r + L) ≠ bump M i := by
              have h' := (mem_children_iff.mp hj).2; rw [this, hp] at h'; cases h'; exact hXb
            rw [this]
            exact ⟨fun h' => absurd h' (hcolx i), fun h' => absurd h' hxi⟩
        · intro hjb
          have hjx : j < r + L := by
            by_contra h'
            have : j = r + L := by omega
            have h' := (mem_children_iff.mp hj).2; rw [this, hp] at h'; cases h'
            rw [this] at hjb; exact hXb hjb
          rw [children_N2 hlen hL hp hd0e (by omega) hn2 hjx])
    (fun i hi _ hd => oShapeD_of_oShape hi hd
      (hOS_t1X hx hR0 hZ2 hSD hZ1 hUAT hUAB hXu hXbD hp i hi hd))
    (fun i hi _ hd => dv_shapeX hx hR0 hZ2 hSD hZ1 hUAT hUAB hXu hXbD hp hi hd)
    (fun c' hc' _ => single_o hCN hGN (by omega))
    (fun i hi _ => hGN.ot_v i (by omega))
    (by
      -- hScO
      intro i c' hi hB hc' hcb hcu _
      have hcl := (mem_children hc').2
      rcases Nat.lt_or_ge c' (r + L) with h | h
      · exact Or.inl h
      · exfalso
        have : c' = r + L := by omega
        have hpc := (mem_children_iff.mp hc').2
        rw [this, hp] at hpc; cases hpc
        exact hB rfl)
    (by
      -- hScU
      intro i hi _ hd
      rcases Nat.lt_or_ge (i + 1) (r + L) with h | h
      · exact Or.inl h
      · exfalso
        have : i + 1 = r + L := by omega
        rw [this] at hd; exact hnvx hd)
    (by
      -- hScB
      intro i j k' hi hB hj hjb hk' _
      have hkl := (mem_children hk').2
      rcases Nat.lt_or_ge k' (r + L) with h | h
      · exact Or.inl h
      · exfalso
        have : k' = r + L := by omega
        have hpk := (mem_children_iff.mp hk').2
        rw [this, hp] at hpk; cases hpk
        exact hrb i (mem_children_iff.mp hj).2 hjb)
    (by
      -- hLeaf
      intro i Lc c' R hi hB hd hv hch hc'
      right; right
      rw [hc']; exact hrArg)
    (rkM true c + 1) true c (Nat.lt_succ_self _) hcD (Or.inl hcx)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hLB, _⟩ := key.1
  exact hLB

end

/-! ## The class and the class theorem -/

/-- **Class cnt**: the last column is not the bump child of its parent, and no column upgrades to it. -/
def ClsCnt (A : Mat) : Prop :=
  (∀ q, par A 0 (A.length - 1) = some q → col A (A.length - 1) ≠ bump A q) ∧
  (∀ i, upg A i ≠ some (A.length - 1))

/-- The complement of the classes bump (`col x = bump q`) and upg (`upg(x − 1) = x`) is `ClsCnt`. -/
theorem clsCnt_of_not {A : Mat}
    (hb : ¬ ∃ q, par A 0 (A.length - 1) = some q ∧ col A (A.length - 1) = bump A q)
    (hu : upg A (A.length - 1 - 1) ≠ some (A.length - 1)) : ClsCnt A := by
  refine ⟨fun q hq h => hb ⟨q, hq, h⟩, fun i hi => ?_⟩
  have hiA : i < A.length := by
    by_contra h'
    unfold upg at hi
    have h1 : entry A 1 i = 0 := entry_out (by omega) 1
    rw [if_pos (Or.inl h1)] at hi; cases hi
  obtain ⟨m, _, _, _, hcase⟩ := upg_spec hi
  rcases hcase with h | ⟨_, h⟩
  · apply hu
    rw [show A.length - 1 - 1 = i by omega]; exact hi
  · omega

/-- In class cnt the last column is a counted child of its parent. -/
theorem clsCnt_counted {A : Mat} (h : ClsCnt A) {q : Nat} (hq : par A 0 (A.length - 1) = some q) :
    Counted A q (A.length - 1) := by
  refine ⟨h.1 q hq, fun hu => ?_⟩
  have hu1 := hu.1
  unfold isUpg at hu1
  obtain ⟨k0, _, hk0⟩ := List.any_eq_true.mp hu1
  exact h.2 k0 (of_decide_eq_true hk0)

/-- The class is not empty: `(0,0,0)(1,1,1)`. -/
example : ClsCnt [(0, 0, 0), (1, 1, 1)] := by
  refine ⟨fun q hq => ?_, fun i hi => ?_⟩
  · have h0 : par [(0, 0, 0), (1, 1, 1)] 0 1 = some 0 := by decide
    have hq' : par [(0, 0, 0), (1, 1, 1)] 0 1 = some q := hq
    rw [h0] at hq'; cases hq'; decide
  · rcases Nat.lt_or_ge i 2 with h | h
    · have h01 : i = 0 ∨ i = 1 := by omega
      rcases h01 with rfl | rfl
      · revert hi; decide
      · revert hi; decide
    · unfold upg at hi
      rw [if_pos (Or.inl (entry_out (show ([(0, 0, 0), (1, 1, 1)] : Mat).length ≤ i from h) 1))] at hi
      cases hi

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 in
/-- **`HCntRoot2` restricted to class cnt.** -/
def HCntRoot2Cnt : Prop :=
  ∀ A, Std A → A ≠ SRO → A ≠ [] → col A (A.length - 1) ≠ (0, 0, 0) → lastTy A = 2 → ClsCnt A →
    ∀ tA, Val A tA → ∀ a b, SuccAt a b tA → ∀ ρA rkA, Cons A ρA → Rk A rkA →
    ∀ k σ rk, Cons (expand A (k + 2)) σ → Rk (expand A (k + 2)) rk →
    ∀ Rt, Anc0 A Rt (A.length - 1) → col A Rt = (0, 0, 0) →
      (∀ j, Rt < j → j ≤ A.length - 1 → entry A 0 j ≠ 0) →
      fsD (ρA.o Rt) (natT k) ≤ σ.o Rt

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 Ytosk.V3Main Ytosk.V3Main.SeedPF
  Ytosk.WfExQ1 Ytosk.WfExQ2 in
/-- **`HCntRoot2` on class cnt**, from the order residuals: `HDropV3`, `HFrameV3`, `Inv3V3` of every standard
matrix, and `T2BelowAtV3U2` (the seed field: the upper bound at the base `(o, r)`). -/
theorem hCntRoot2Cnt_of (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk) : HCntRoot2Cnt := by
  have hG : HGood3 := fun M ρ rk hM hS hne hC hR => by
    obtain ⟨σ, rkS, I⟩ := hInv M hM hS hne
    exact good3_congr I.good (agree_of_cons I.cons hC I.rank)
  intro A hAs hS hE hz ht hcls tA _ a b _ ρ rkA hC hRA k σ rk hCN hRN Rt hRA0 hR0 _
  obtain ⟨hXbA, hXuA⟩ := hcls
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
  have hXb' : ∀ q, par A 0 (r + L) = some q → col A (r + L) ≠ bump A q := by
    intro q hq; rw [← hxe] at hq ⊢; exact hXbA q hq
  have hXu : ∀ i, upg A i ≠ some (r + L) := by
    intro i; rw [← hxe]; exact hXuA i
  have hRA0' : Anc0 A Rt (r + L) := by rw [← hxe]; exact hRA0
  -- `q = r`
  have hA0 : Anc0 A r (r + L) := anc0_of_par A 2 r _ hr2
  obtain ⟨q, hq, hrq0⟩ := anc0_par_exists hA0 (by omega)
  have hqx := par_lt A 0 _ _ hq
  have hqr : q = r := by
    by_contra hne
    have hrq : r < q := by have := hrq0.le; omega
    obtain ⟨pq, hpq0⟩ := par0_of_anc hrq0 (fun h => hne h.symm)
    have h1 := (t2_qn_struct hX hJ hlen hr2
      (show par A 0 (r + L) = some (r + (q - r)) by rw [show r + (q - r) = q by omega]; exact hq)
      (by omega) (by rw [show r + (q - r) = q by omega]; exact hpq0)).1
    rw [show r + (q - r) = q by omega] at h1
    exact hXb' q hq h1
  rw [hqr] at hq
  have hXb : col A (r + L) ≠ bump A r := hXb' r hq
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
  -- the base: lower bound
  obtain ⟨hlt, X, hoX, hXz, hXs⟩ := base_cnt hAs hS IW C0 hz hsrow hlen hr2 hq hXu hGood hCN
  rw [(hag0 r hrA).1] at hlt hoX
  rw [(hag0 r hrA).2] at hoX
  -- the base: upper bound, from the seed field of `T2BelowAtV3U2`
  have hB := hBXU2 A ρ0 rk0 C0 hz hsrow r L hlen hr2 (k + 2) (by omega)
    (fun m h1 _ τ hτ => hGood m h1 τ hτ) σ hCN (fun b j _ hj => by
      cases b
      · exact hGN.ot_v j hj
      · exact hGN.ot_o j hj)
  have hUB : σ.o r ≤ ρ.o r := by
    have h := (hB.2.1 r (Or.inl ⟨hq, rfl⟩)).1.1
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
  obtain ⟨he2r, h1lt⟩ := par2_facts hX.z2 (show r + L < A.length by omega) hr2
  have he0lt := anc0_e0_lt hA0 (by omega)
  have hd0e : entry A 0 (r + L) = entry A 0 r + d0 := by omega
  have hrb : ∀ p, par A 0 r = some p → col A r ≠ bump A p := fun p _ h => by
    have := e2_of_col (show col A r = (entry A 0 p + 1, entry A 1 p, 1) from h); omega
  have hUN : UAT (TRIO.gexp A r L d0 d1 (k + 2)) := by
    rw [← hexp (k + 2)]; exact (sInvX_expand hX (k + 2)).toSInv.uat
  have hT : (TRIO.gexp A r L d0 d1 (k + 2)).take (r + L) = A.take (r + L) := gexp_take_x hlen (by omega)
  have hIU : ∀ c, c < r + L → topped A c = true →
      isUpg (TRIO.gexp A r L d0 d1 (k + 2)) c = isUpg A c := by
    intro c hc htM
    apply isUpg_topped_take (by omega) (by omega) hT S.uat hUN hc _ htM
    rw [topped_N2 (d1 := d1) hlen hL hq hd0e (by omega) hXu hXb he2r hc]
    exact htM
  have hRtK : Rt < r + L := by
    rcases Nat.lt_or_ge Rt (r + L) with h | h
    · exact h
    · exfalso
      have hRx : Rt = r + L := by have := hRA0'.le; omega
      apply hz; rw [hxe, ← hRx]; exact hR0
  exact t2_engine_cnt hlen hL hq hd0e (by omega) hXu hXb hrb he2r hIU S.r0p S.z2 S.sibDec S.z1c S.uat
    S.uab S.r12 S.bumpE2 hC hGA hRA hCN hGN hRN hBase hrArg Rt hRA0' hRtK

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 in
/-- **`HCntRoot2` restricted to the complement of class cnt**: class bump (`x` is the bump child of its
parent) or class upg (`x − 1` upgrades to `x`). -/
def HCntRoot2Rest : Prop :=
  ∀ A, Std A → A ≠ SRO → A ≠ [] → col A (A.length - 1) ≠ (0, 0, 0) → lastTy A = 2 →
    ((∃ q, par A 0 (A.length - 1) = some q ∧ col A (A.length - 1) = bump A q) ∨
      upg A (A.length - 1 - 1) = some (A.length - 1)) →
    ∀ tA, Val A tA → ∀ a b, SuccAt a b tA → ∀ ρA rkA, Cons A ρA → Rk A rkA →
    ∀ k σ rk, Cons (expand A (k + 2)) σ → Rk (expand A (k + 2)) rk →
    ∀ Rt, Anc0 A Rt (A.length - 1) → col A Rt = (0, 0, 0) →
      (∀ j, Rt < j → j ≤ A.length - 1 → entry A 0 j ≠ 0) →
      fsD (ρA.o Rt) (natT k) ≤ σ.o Rt

/-- **The classes are exhaustive**: `HCntRoot2` from class cnt and the two other classes. -/
theorem hCntRoot2_of_classes (hC : HCntRoot2Cnt) (hR : HCntRoot2Rest) : WfCofC3.HCntRoot2 := by
  intro A hAs hS hE hz ht
  by_cases hb : ∃ q, par A 0 (A.length - 1) = some q ∧ col A (A.length - 1) = bump A q
  · exact hR A hAs hS hE hz ht (Or.inl hb)
  · by_cases hu : upg A (A.length - 1 - 1) = some (A.length - 1)
    · exact hR A hAs hS hE hz ht (Or.inr hu)
    · exact hC A hAs hS hE hz ht (clsCnt_of_not hb hu)

end Ytosk.ALbC

#print axioms Ytosk.ALbC.hCntRoot2_of_classes
#print axioms Ytosk.ALbC.t2_engine_cnt
#print axioms Ytosk.ALbC.clsCnt_of_not
#print axioms Ytosk.ALbC.hCntRoot2Cnt_of
