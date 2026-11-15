/-
**下界のエンジン: 2 つの行列 `M`・`N` の形（`t2_assembleOT` と同じ仮定の形）。2026-11-15。**

順序保存の側の組み立て `t2_assembleOT`（V3ExpT2AO）は、`bnd` より前の構造の一致（`hchA`・`he`・`hpar1`・`hupg`・
`hcnt`・`hxSW`・`hupS`・`hbjN`・`hbjS`・`hbkS`）と `D = DepS M S` の形（`hDvNil`・`hOS`・`hVSh`）を仮定に取る。
`lb_assemble` は同じ仮定から、基の種 `SE` の閉包（鎖）の上ではさみうちを運ぶ。

- `σ` は `N` の値（`Cons N σ`・`Good3 N σ`）。鎖の基でない呼び出しで「`σ` が `M` の等式を満たす」ことは、
  構造の一致から出る（`oRhs_eq_chain`・`vRhs_eq_chain`）。
- `D` の外で値が同じこと（`hoff`、`t2_off_gen` の結論）は仮定に取る。
- 鎖の基でない呼び出しが `S` の種でも弱い呼び出し `W` でもないこと（`hnSo`・`hnSv`）は仮定に取る。
- `bnd` 以後の列への依存は、仮定 `hxSW`・`hupS`・`hbjS`・`hbkS` から鎖には現れない。
-/
import Ytosk.V3ALbEDepS

namespace Ytosk.ALbE
open T Ytosk Ytosk.LB

section
variable {M N : Mat} {S W : Bool → Nat → Prop} {bnd : Nat} {σ : Valn}

/-- The `o` equation of `N` is the `o` equation of `M` at a column before `bnd` that is neither a seed nor a
weak call. -/
theorem oRhs_eq_chain
    (hchA : ∀ i, i < bnd → children N i = children M i)
    (hcnt : ∀ i c, i < bnd → ¬ S true i → c ∈ children M i → c < bnd → (Counted N i c ↔ Counted M i c))
    (hxSW : ∀ i c, i < bnd → c ∈ children M i → bnd ≤ c → S true i ∨ W true i)
    {i : Nat} (hi : i < bnd) (hnS : ¬ S true i) (hnW : ¬ W true i) :
    oRhs N σ i = oRhs M σ i := by
  unfold oRhs
  rw [hchA i hi]
  congr 3
  apply List.map_congr_left
  intro c hc
  have hcb : c < bnd := by
    by_contra h'
    rcases hxSW i c hi hc (by omega) with h | h
    · exact hnS h
    · exact hnW h
  exact cnt_eq_of (hcnt i c hi hnS hc hcb) rfl

/-- The `v` equation of `N` is the `v` equation of `M` at a column before `bnd` that is not a seed. -/
theorem vRhs_eq_chain
    (hchA : ∀ i, i < bnd → children N i = children M i)
    (he : ∀ y i, i < bnd → entry N y i = entry M y i)
    (hpar1 : ∀ i, i < bnd → par N 1 i = par M 1 i)
    (hupg : ∀ i, i < bnd → ¬ S false i → upg N i = upg M i)
    (hbjN : ∀ i j, i < bnd → j ∈ children N i → bnd ≤ j → col N j ≠ bump N i)
    (hbjS : ∀ i j, i < bnd → j ∈ children M i → bnd ≤ j → col M j = bump M i → S false i)
    {i : Nat} (hi : i < bnd) (hnS : ¬ S false i) :
    vRhs N σ i = vRhs M σ i := by
  have hbump : bump N i = bump M i := by unfold bump; rw [he 0 i hi, he 1 i hi]
  apply vRhs_eq_of (he 1 i hi) (he 2 i hi)
  · intro _; rw [hpar1 i hi]
  · intro _ _; rw [hupg i hi hnS]
  · intro _ _
    rw [hchA i hi]
    congr 2
    apply List.map_congr_left
    intro j hj
    rcases Nat.lt_or_ge j bnd with hjb | hjb
    · have hcol : col N j = col M j := by
        rw [col_eq_entries, col_eq_entries, he 0 j hjb, he 1 j hjb, he 2 j hjb]
      apply bumpTerm_eq_of
      · rw [hcol, hbump]
      · intro _; rw [hchA j hjb]
    · have hN : col N j ≠ bump N i := hbjN i j hi (by rw [hchA i hi]; exact hj) hjb
      have hM : col M j ≠ bump M i := fun h => hnS (hbjS i j hi hj hjb h)
      unfold bumpTerm
      rw [if_neg hN, if_neg hM]

end

section
variable {M N : Mat} {ρ σ : Valn} {rkM : Bool → Nat → Nat} {η : T}

/-- **The lower-bound engine for two matrices**, with the hypotheses of `t2_assembleOT`: structural agreement
of `M` and `N` before `bnd`, the shape of `D = DepS M S`, the values outside `D`. The chain is the closure of the
base seeds `SE` (inside `D`); the sandwich is given at `SE` and carried to every call of the chain before
`bnd`. -/
theorem lb_assemble {S W SE : Bool → Nat → Prop} {bnd : Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM) (hCN : Cons N σ) (hGN : Good3 N σ)
    (hbM : bnd ≤ M.length) (hbN : bnd ≤ N.length)
    -- structural agreement before `bnd`
    (hchA : ∀ i, i < bnd → children N i = children M i)
    (he : ∀ y i, i < bnd → entry N y i = entry M y i)
    (hpar1 : ∀ i, i < bnd → par N 1 i = par M 1 i)
    (hupg : ∀ i, i < bnd → ¬ S false i → upg N i = upg M i)
    (hcnt : ∀ i c, i < bnd → ¬ S true i → c ∈ children M i → c < bnd → (Counted N i c ↔ Counted M i c))
    (hxSW : ∀ i c, i < bnd → c ∈ children M i → bnd ≤ c → S true i ∨ W true i)
    (hupS : ∀ i k, i < bnd → upg M i = some k → bnd ≤ k → S false i)
    (hbjN : ∀ i j, i < bnd → j ∈ children N i → bnd ≤ j → col N j ≠ bump N i)
    (hbjS : ∀ i j, i < bnd → j ∈ children M i → bnd ≤ j → col M j = bump M i → S false i)
    (hbkS : ∀ i j k, i < bnd → j ∈ children M i → j < bnd → col M j = bump M i → k ∈ children M j →
      bnd ≤ k → S false i)
    -- the shape of `D` in `M`
    (hDvNil : ∀ c, c < bnd → ¬ W true c → ¬ S true c → DepS M S false c → CL M c = [])
    (hOS : ∀ i, i < bnd → ¬ S true i → ¬ W true i → DepS M S true i → ¬ DepS M S false i →
      ∃ L c R, children M i = L ++ c :: R ∧ Counted M i c ∧ DepS M S true c ∧
        (∀ d ∈ R, ¬ Counted M i d) ∧ (∀ d ∈ L, Counted M i d → ¬ DepS M S true d))
    (hVSh : ∀ i, i < bnd → ¬ S false i → DepS M S false i →
      (∀ m, par M 1 i = some m → ¬ DepS M S false m) ∧
      (entry M 2 i ≠ 0 → ∃ Lb Kb j k, children M i = Lb ++ [j] ∧ col M j = bump M i ∧
        children M j = Kb ++ [k] ∧ (∀ d ∈ Kb, ¬ DepS M S true d) ∧
        (∀ d ∈ Lb, ∀ e ∈ children M d, ¬ DepS M S true e)))
    -- values outside `D`
    (hoff : ∀ i, i < bnd → (¬ DepS M S true i → σ.o i = ρ.o i) ∧ (¬ DepS M S false i → σ.v i = ρ.v i))
    -- the chain and its bases
    (hsub : ∀ b j, SE b j → DepS M S b j)
    (hnSo : ∀ i, i < bnd → DepS M SE true i → ¬ SE true i → ¬ S true i ∧ ¬ W true i)
    (hnSv : ∀ i, i < bnd → DepS M SE false i → ¬ SE false i → ¬ S false i)
    (hBo : ∀ i, SE true i → RO η (ρ.o i) (σ.o i))
    (hBv : ∀ i, SE false i → RS η (ρ.v i) (σ.v i))
    (hLeaf : ∀ i L c R, i < bnd → DepS M SE true i → ¬ SE true i → ¬ DepS M S false i →
      children M i = L ++ c :: R → SE true c →
      σ.o i ≤ ρ.o i ∨ (∀ s' y', σ.o c = psi s' y' z → ¬ Trig (ρ.v i) (preState M ρ i L) s' y') ∨
        (∀ s, ρ.o c = psi s z z → ∃ s', σ.o c = psi s' z z)) :
    (∀ i, i < bnd → DepS M SE true i → RO η (ρ.o i) (σ.o i)) ∧
      (∀ i, i < bnd → DepS M SE false i → RS η (ρ.v i) (σ.v i)) := by
  have hkey := lb_engine_chain' (η := η) (D := DepS M S) (E := DSb M SE bnd) (Bo := SE true)
    (Bv := SE false) hC hG hRM hbM (fun _ _ h => h.2)
    (fun i hi h => (hoff i hi).1 h) (fun i hi h => (hoff i hi).2 h) hBo hBv
    (fun i hi hB => by
      obtain ⟨hnS, hnW⟩ := hnSo i hi.2 hi.1 hB
      have hib := hi.2
      rw [(hCN i (by omega)).1]
      exact oRhs_eq_chain hchA hcnt hxSW hi.2 hnS hnW)
    (fun i hi hB => by
      have hnS := hnSv i hi.2 hi.1 hB
      have hib := hi.2
      rw [(hCN i (by omega)).2]
      exact vRhs_eq_chain hchA he hpar1 hupg hbjN hbjS hi.2 hnS)
    (fun i hi hB => by
      obtain ⟨hnS, hnW⟩ := hnSo i hi.2 hi.1 hB
      refine oShapeS_of_depS hsub hi.2 hi.1 hB (hDvNil i hi.2 hnW hnS)
        (fun hnv => hOS i hi.2 hnS hnW (depS_trans hsub hi.1) hnv) (fun c hc _ => ?_)
      by_contra h'
      rcases hxSW i c hi.2 hc (by omega) with h | h
      · exact hnS h
      · exact hnW h)
    (fun i hi hB => by
      have hnS := hnSv i hi.2 hi.1 hB
      refine vShapeS_of_depS hsub hi.1 hB (hVSh i hi.2 hnS (depS_trans hsub hi.1))
        (fun k hu _ => ?_) (fun j hj hjb k hk _ => ?_)
      · by_contra h'
        exact hnS (hupS i k hi.2 hu (by omega))
      · by_contra h'
        rcases Nat.lt_or_ge j bnd with hjl | hjl
        · exact hnS (hbkS i j k hi.2 hj hjl hjb hk (by omega))
        · exact hnS (hbjS i j hi.2 hj hjl hjb))
    (fun i hi => single_o hCN hGN (Nat.lt_of_lt_of_le hi.2 hbN))
    (fun i hi => hGN.ot_v i (Nat.lt_of_lt_of_le hi.2 hbN))
    (fun i L c R hi hB hv hch hBc => hLeaf i L c R hi.2 hi.1 hB hv hch hBc)
  exact ⟨fun i hi hd => hkey.1 i ⟨hd, hi⟩, fun i hi hd => hkey.2 i ⟨hd, hi⟩⟩

/-- **The lower bound at an `o` call of the chain**, two-matrix form. -/
theorem lb_assemble_fsD {S W SE : Bool → Nat → Prop} {bnd : Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM) (hCN : Cons N σ) (hGN : Good3 N σ)
    (hbM : bnd ≤ M.length) (hbN : bnd ≤ N.length)
    (hchA : ∀ i, i < bnd → children N i = children M i)
    (he : ∀ y i, i < bnd → entry N y i = entry M y i)
    (hpar1 : ∀ i, i < bnd → par N 1 i = par M 1 i)
    (hupg : ∀ i, i < bnd → ¬ S false i → upg N i = upg M i)
    (hcnt : ∀ i c, i < bnd → ¬ S true i → c ∈ children M i → c < bnd → (Counted N i c ↔ Counted M i c))
    (hxSW : ∀ i c, i < bnd → c ∈ children M i → bnd ≤ c → S true i ∨ W true i)
    (hupS : ∀ i k, i < bnd → upg M i = some k → bnd ≤ k → S false i)
    (hbjN : ∀ i j, i < bnd → j ∈ children N i → bnd ≤ j → col N j ≠ bump N i)
    (hbjS : ∀ i j, i < bnd → j ∈ children M i → bnd ≤ j → col M j = bump M i → S false i)
    (hbkS : ∀ i j k, i < bnd → j ∈ children M i → j < bnd → col M j = bump M i → k ∈ children M j →
      bnd ≤ k → S false i)
    (hDvNil : ∀ c, c < bnd → ¬ W true c → ¬ S true c → DepS M S false c → CL M c = [])
    (hOS : ∀ i, i < bnd → ¬ S true i → ¬ W true i → DepS M S true i → ¬ DepS M S false i →
      ∃ L c R, children M i = L ++ c :: R ∧ Counted M i c ∧ DepS M S true c ∧
        (∀ d ∈ R, ¬ Counted M i d) ∧ (∀ d ∈ L, Counted M i d → ¬ DepS M S true d))
    (hVSh : ∀ i, i < bnd → ¬ S false i → DepS M S false i →
      (∀ m, par M 1 i = some m → ¬ DepS M S false m) ∧
      (entry M 2 i ≠ 0 → ∃ Lb Kb j k, children M i = Lb ++ [j] ∧ col M j = bump M i ∧
        children M j = Kb ++ [k] ∧ (∀ d ∈ Kb, ¬ DepS M S true d) ∧
        (∀ d ∈ Lb, ∀ e ∈ children M d, ¬ DepS M S true e)))
    (hoff : ∀ i, i < bnd → (¬ DepS M S true i → σ.o i = ρ.o i) ∧ (¬ DepS M S false i → σ.v i = ρ.v i))
    (hsub : ∀ b j, SE b j → DepS M S b j)
    (hnSo : ∀ i, i < bnd → DepS M SE true i → ¬ SE true i → ¬ S true i ∧ ¬ W true i)
    (hnSv : ∀ i, i < bnd → DepS M SE false i → ¬ SE false i → ¬ S false i)
    (hBo : ∀ i, SE true i → RO η (ρ.o i) (σ.o i))
    (hBv : ∀ i, SE false i → RS η (ρ.v i) (σ.v i))
    (hLeaf : ∀ i L c R, i < bnd → DepS M SE true i → ¬ SE true i → ¬ DepS M S false i →
      children M i = L ++ c :: R → SE true c →
      σ.o i ≤ ρ.o i ∨ (∀ s' y', σ.o c = psi s' y' z → ¬ Trig (ρ.v i) (preState M ρ i L) s' y') ∨
        (∀ s, ρ.o c = psi s z z → ∃ s', σ.o c = psi s' z z))
    {i : Nat} (hi : i < bnd) (hd : DepS M SE true i) : fsD (ρ.o i) η ≤ σ.o i :=
  ro_lb ((lb_assemble hC hG hRM hCN hGN hbM hbN hchA he hpar1 hupg hcnt hxSW hupS hbjN hbjS hbkS
    hDvNil hOS hVSh hoff hsub hnSo hnSv hBo hBv hLeaf).1 i hi hd)

end

end Ytosk.ALbE

#print axioms Ytosk.ALbE.lb_assemble
#print axioms Ytosk.ALbE.lb_assemble_fsD
