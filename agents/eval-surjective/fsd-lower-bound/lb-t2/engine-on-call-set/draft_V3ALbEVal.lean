/-
**下界のエンジン: 値の形と、`DepX` の形からの橋。2026-11-15。**

`lb_engine_chain`（V3ALbESet）の 2 つの使い方。

1. `lb_engine_val`: 変わる呼び出しの集合 `D` を引数に取らない形。`D` を「`σ` と `ρ` の値が違う呼び出し」に取ると、
   `hOffO`・`hOffV` は自明になり、形の仮定の「`D` に入らない」は「値が同じ」になる（`OShapeV`・`VShapeV`）。
   列の上界 `X` も要らない（鎖 `E` の列が行列の中にあることだけ）。
2. `oShapeS_of_oShapeD`・`vShapeS_of_vShape`: 既存の形の補題（`OShapeD`・`VShape`、`DepX M x` について）から、
   `D = E = DepX M x ∧ 列 < X` での `OShapeS`・`VShapeS` を出す。`lb_engine_depX` はその形のエンジン
   （`lb_engine_gen` の仮定から `glueQ` を除いたもの。基は範囲 `X` の中に置く）。
-/
import Ytosk.V3ALbESet

namespace Ytosk.ALbE
open T Ytosk Ytosk.LB Ytosk.WfQrL1 Ytosk.WfQrL2 Ytosk.WfQrL3 Ytosk.WfQrL4 Ytosk.WfQrL10

/-- `OShapeS` with "not in `D`" replaced by "`σ` has the value of `ρ`". -/
def OShapeV (M : Mat) (ρ σ : Valn) (E : Bool → Nat → Prop) (i : Nat) : Prop :=
  (E false i ∧
    ∀ d ∈ children M i, col M d = bump M i ∨ (isUpg M d = true ∧ topped M d = true)) ∨
  (σ.v i = ρ.v i ∧ ∃ L c R, children M i = L ++ c :: R ∧ col M c ≠ bump M i ∧
    ¬ (isUpg M c = true ∧ topped M c = true) ∧
    (∀ d ∈ R, col M d = bump M i ∨ (isUpg M d = true ∧ topped M d = true)) ∧
    (∀ d ∈ L, Counted M i d → σ.o d = ρ.o d) ∧ E true c)

/-- `VShapeS` with "not in `D`" replaced by "`σ` has the value of `ρ`". -/
def VShapeV (M : Mat) (ρ σ : Valn) (E : Bool → Nat → Prop) (i : Nat) : Prop :=
  entry M 1 i ≠ 0 ∧ (∀ m, par M 1 i = some m → σ.v m = ρ.v m) ∧
    ((entry M 2 i = 0 ∧ ∃ k, upg M i = some k ∧ E false k) ∨
     (entry M 2 i ≠ 0 ∧ ∃ L K j k, children M i = L ++ [j] ∧ col M j = bump M i ∧
        children M j = K ++ [k] ∧ E true k ∧ (∀ d ∈ K, σ.o d = ρ.o d) ∧
        (∀ d ∈ L, col M d = bump M i → ∀ e ∈ children M d, σ.o e = ρ.o e)))

/-- The calls at which `σ` differs from `ρ`. -/
def Chg (ρ σ : Valn) : Bool → Nat → Prop
  | true, i => σ.o i ≠ ρ.o i
  | false, i => σ.v i ≠ ρ.v i

theorem oShapeS_of_oShapeV {M : Mat} {ρ σ : Valn} {E : Bool → Nat → Prop} {i : Nat}
    (h : OShapeV M ρ σ E i) : OShapeS M (Chg ρ σ) E i := by
  rcases h with ⟨hv, hnc⟩ | ⟨hv, L, c, R, hch, hcb, hcu, hR, hL, hc⟩
  · exact Or.inl ⟨hv, hnc⟩
  · exact Or.inr ⟨fun h => h hv, L, c, R, hch, hcb, hcu, hR, fun d hd hcn h => h (hL d hd hcn), hc⟩

theorem vShapeS_of_vShapeV {M : Mat} {ρ σ : Valn} {E : Bool → Nat → Prop} {i : Nat}
    (h : VShapeV M ρ σ E i) : VShapeS M (Chg ρ σ) E i := by
  obtain ⟨h1, hp, hcase⟩ := h
  refine ⟨h1, fun m hm h => h (hp m hm), ?_⟩
  rcases hcase with ⟨h2, k, hu, hk⟩ | ⟨h2, L, K, j, k, hch, hjb, hchj, hk, hK, hL⟩
  · exact Or.inl ⟨h2, k, hu, hk⟩
  · exact Or.inr ⟨h2, L, K, j, k, hch, hjb, hchj, hk, fun d hd h => h (hK d hd),
      fun d hd hdb e he h => h (hL d hd hdb e he)⟩

section
variable {M : Mat} {ρ σ : Valn} {rkM : Bool → Nat → Nat} {η : T}

/-- **The engine in value form**: no set of changed calls and no bound on the columns. At a non-base call of
the chain `E`, `σ` satisfies the equation of `M`, one dependency is in `E`, and `σ` has the value of `ρ` at the
other inputs of the frame. -/
theorem lb_engine_val (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    {E : Bool → Nat → Prop} {Bo Bv : Nat → Prop}
    (hEM : ∀ b i, E b i → i < M.length)
    (hBo : ∀ i, Bo i → RO η (ρ.o i) (σ.o i))
    (hBv : ∀ i, Bv i → RS η (ρ.v i) (σ.v i))
    (hEo : ∀ i, E true i → ¬ Bo i → σ.o i = oRhs M σ i)
    (hEv : ∀ i, E false i → ¬ Bv i → σ.v i = vRhs M σ i)
    (hOS : ∀ i, E true i → ¬ Bo i → OShapeV M ρ σ E i)
    (hVS : ∀ i, E false i → ¬ Bv i → VShapeV M ρ σ E i)
    (hSo : ∀ i, E true i → Single (σ.o i))
    (hSv : ∀ i, E false i → isOT (σ.v i) = true)
    (hLeaf : ∀ i L c R, E true i → ¬ Bo i → σ.v i = ρ.v i → children M i = L ++ c :: R → Bo c →
      σ.o i ≤ ρ.o i ∨ (∀ s' y', σ.o c = psi s' y' z → ¬ Trig (ρ.v i) (preState M ρ i L) s' y') ∨
        (∀ s, ρ.o c = psi s z z → ∃ s', σ.o c = psi s' z z)) :
    (∀ i, E true i → RO η (ρ.o i) (σ.o i)) ∧ (∀ i, E false i → RS η (ρ.v i) (σ.v i)) :=
  lb_engine_chain' (D := Chg ρ σ) (X := M.length) hC hG hRM (Nat.le_refl _) hEM
    (fun _ _ h => Classical.not_not.mp h) (fun _ _ h => Classical.not_not.mp h) hBo hBv hEo hEv
    (fun i hi hB => oShapeS_of_oShapeV (hOS i hi hB))
    (fun i hi hB => vShapeS_of_vShapeV (hVS i hi hB)) hSo hSv
    (fun i L c R hi hB hv hch hBc => hLeaf i L c R hi hB (Classical.not_not.mp hv) hch hBc)

/-- **The lower bound at an `o` call of the chain**, value form. -/
theorem lb_val_fsD (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    {E : Bool → Nat → Prop} {Bo Bv : Nat → Prop}
    (hEM : ∀ b i, E b i → i < M.length)
    (hBo : ∀ i, Bo i → RO η (ρ.o i) (σ.o i))
    (hBv : ∀ i, Bv i → RS η (ρ.v i) (σ.v i))
    (hEo : ∀ i, E true i → ¬ Bo i → σ.o i = oRhs M σ i)
    (hEv : ∀ i, E false i → ¬ Bv i → σ.v i = vRhs M σ i)
    (hOS : ∀ i, E true i → ¬ Bo i → OShapeV M ρ σ E i)
    (hVS : ∀ i, E false i → ¬ Bv i → VShapeV M ρ σ E i)
    (hSo : ∀ i, E true i → Single (σ.o i))
    (hSv : ∀ i, E false i → isOT (σ.v i) = true)
    (hLeaf : ∀ i L c R, E true i → ¬ Bo i → σ.v i = ρ.v i → children M i = L ++ c :: R → Bo c →
      σ.o i ≤ ρ.o i ∨ (∀ s' y', σ.o c = psi s' y' z → ¬ Trig (ρ.v i) (preState M ρ i L) s' y') ∨
        (∀ s, ρ.o c = psi s z z → ∃ s', σ.o c = psi s' z z))
    {i : Nat} (hi : E true i) : fsD (ρ.o i) η ≤ σ.o i :=
  ro_lb ((lb_engine_val hC hG hRM hEM hBo hBv hEo hEv hOS hVS hSo hSv hLeaf).1 i hi)

end

/-! ## `DepX` の形からの橋 -/

/-- The calls below `X` that reach `o(x)`. -/
def DX (M : Mat) (x X : Nat) : Bool → Nat → Prop := fun b i => DepX M x b i ∧ i < X

theorem oShapeS_of_oShapeD {M : Mat} {x X i : Nat} (hi : i < X) (h : OShapeD M x i)
    (hc : ∀ c ∈ children M i, DepX M x true c → c < X) :
    OShapeS M (DX M x X) (DX M x X) i := by
  rcases h with ⟨hv, hnc⟩ | ⟨hv, L, c, R, hch, hcb, hcu, hR, hLnd, hcd⟩
  · exact Or.inl ⟨⟨hv, hi⟩, hnc⟩
  · exact Or.inr ⟨fun h => hv h.1, L, c, R, hch, hcb, hcu, hR, fun d hd hcn h => hLnd d hd hcn h.1,
      ⟨hcd, hc c (by rw [hch]; simp) hcd⟩⟩

theorem vShapeS_of_vShape {M : Mat} {x X i : Nat} (h : VShape M x i)
    (hU : ∀ k, upg M i = some k → DepX M x false k → k < X)
    (hB : ∀ j ∈ children M i, col M j = bump M i → ∀ k ∈ children M j, DepX M x true k → k < X) :
    VShapeS M (DX M x X) (DX M x X) i := by
  obtain ⟨h1, hpd, hcase⟩ := h
  refine ⟨h1, fun m hm h => hpd m hm h.1, ?_⟩
  rcases hcase with ⟨h2, hu, -, hkd⟩ | ⟨h2, L, K, j, k, hch, hjb, hchj, hkd, hKnd, hLnd⟩
  · exact Or.inl ⟨h2, _, hu, hkd, hU _ hu hkd⟩
  · exact Or.inr ⟨h2, L, K, j, k, hch, hjb, hchj,
      ⟨hkd, hB j (by rw [hch]; simp) hjb k (by rw [hchj]; simp) hkd⟩,
      fun d hd h => hKnd d hd h.1, fun d hd _ e he h => (hLnd d hd e he).2 h.1⟩

section
variable {M : Mat} {x : Nat} {ρ σ : Valn} {rkM : Bool → Nat → Nat} {η : T}

/-- **The engine on the calls below `X` that reach `o(x)`**: the hypotheses of `lb_engine_gen` without the glued
valuation (`σ` satisfies the equations of `M` and has the values of `ρ` outside the set). The base calls lie
below `X`. -/
theorem lb_engine_depX (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    {X : Nat} (hXM : X ≤ M.length) {Bo Bv : Nat → Prop}
    (hOffO : ∀ i, i < X → ¬ DepX M x true i → σ.o i = ρ.o i)
    (hOffV : ∀ i, i < X → ¬ DepX M x false i → σ.v i = ρ.v i)
    (hBo : ∀ i, Bo i → RO η (ρ.o i) (σ.o i))
    (hBv : ∀ i, Bv i → RS η (ρ.v i) (σ.v i))
    (hEo : ∀ i, i < X → ¬ Bo i → DepX M x true i → σ.o i = oRhs M σ i)
    (hEv : ∀ i, i < X → ¬ Bv i → DepX M x false i → σ.v i = vRhs M σ i)
    (hOS : ∀ i, i < X → ¬ Bo i → DepX M x true i → OShapeD M x i)
    (hVS : ∀ i, i < X → ¬ Bv i → DepX M x false i → VShape M x i)
    (hSo : ∀ c, c < X → DepX M x true c → Single (σ.o c))
    (hSv : ∀ i, i < X → DepX M x false i → isOT (σ.v i) = true)
    (hScO : ∀ i c, i < X → ¬ Bo i → c ∈ children M i → DepX M x true c → c < X)
    (hScU : ∀ i k, i < X → ¬ Bv i → upg M i = some k → DepX M x false k → k < X)
    (hScB : ∀ i j k, i < X → ¬ Bv i → j ∈ children M i → col M j = bump M i → k ∈ children M j →
      DepX M x true k → k < X)
    (hLeaf : ∀ i L c R, i < X → ¬ Bo i → DepX M x true i → ¬ DepX M x false i →
      children M i = L ++ c :: R → Bo c →
      σ.o i ≤ ρ.o i ∨ (∀ s' y', σ.o c = psi s' y' z → ¬ Trig (ρ.v i) (preState M ρ i L) s' y') ∨
        (∀ s, ρ.o c = psi s z z → ∃ s', σ.o c = psi s' z z)) :
    (∀ i, i < X → DepX M x true i → RO η (ρ.o i) (σ.o i)) ∧
      (∀ i, i < X → DepX M x false i → RS η (ρ.v i) (σ.v i)) := by
  have key := lb_engine_chain' (η := η) (D := DX M x X) (E := DX M x X) (Bo := Bo) (Bv := Bv) hC hG hRM hXM
    (fun _ _ h => h.2)
    (fun i hi h => hOffO i hi (fun hd => h ⟨hd, hi⟩))
    (fun i hi h => hOffV i hi (fun hd => h ⟨hd, hi⟩)) hBo hBv
    (fun i hi hB => hEo i hi.2 hB hi.1) (fun i hi hB => hEv i hi.2 hB hi.1)
    (fun i hi hB => oShapeS_of_oShapeD hi.2 (hOS i hi.2 hB hi.1) (fun c hc hcd => hScO i c hi.2 hB hc hcd))
    (fun i hi hB => vShapeS_of_vShape (hVS i hi.2 hB hi.1) (fun k hu hkd => hScU i k hi.2 hB hu hkd)
      (fun j hj hjb k hk hkd => hScB i j k hi.2 hB hj hjb hk hkd))
    (fun i hi => hSo i hi.2 hi.1) (fun i hi => hSv i hi.2 hi.1)
    (fun i L c R hi hB hv hch hBc => hLeaf i L c R hi.2 hB hi.1
      (fun hd => hv ⟨hd, hi.2⟩) hch hBc)
  exact ⟨fun i hi hd => key.1 i ⟨hd, hi⟩, fun i hi hd => key.2 i ⟨hd, hi⟩⟩

end

end Ytosk.ALbE

#print axioms Ytosk.ALbE.lb_engine_val
#print axioms Ytosk.ALbE.lb_val_fsD
#print axioms Ytosk.ALbE.lb_engine_depX
