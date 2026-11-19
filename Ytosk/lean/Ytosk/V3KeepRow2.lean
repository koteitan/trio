import Ytosk.V3KeepShape

namespace Ytosk.AT1
open T Classical WfExQ1 WfExQ2 V3Main

/-- The remaining keep-frame condition: the parent's row 2 is nonzero. -/
def KeepRow2 (M : Mat) (ρ : Valn) : Prop :=
  ∀ i, i < M.length → ∀ (L : List Nat) (c : Nat) (R : List Nat), children M i = L ++ c :: R →
    Counted M i c → ∀ y, ρ.o c = psi (ρ.v i) y z → y ≠ z → lt (preState M ρ i L) y = true →
      (split y (psi (succ (ρ.v i)) z z)).2 = z → entry M 2 i ≠ 0

def HKeepRow2 : Prop := ∀ M ρ rk, StepCtx3 M ρ rk → KeepRow2 M ρ

theorem keepShapeR_of_row2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hX : SInvX M) (hJ : RowJ M) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    (h : KeepRow2 M ρ) : KeepShapeR M ρ := by
  intro i hi L c R hch hcnt y ho hy ht hl
  have hc : c ∈ children M i := by rw [hch]; simp
  have he1 := keep_row_eq hX hJ hC hG hR hc hcnt ho hy
  have he2 := h i hi L c R hch hcnt y ho hy ht hl
  exact ⟨by omega, by have := hX.z2 i; omega⟩

theorem hKeepUpg_of_row2 (h : HKeepRow2) : HKeepUpg := by
  apply hKeepUpg_of_shapeR
  intro M ρ rk C
  obtain ⟨hX, hJ⟩ := sInvXJ_std C.std C.ne
  exact keepShapeR_of_row2 hX hJ C.I.cons C.I.good C.I.rank (h M ρ rk C)

end Ytosk.AT1

#print axioms Ytosk.AT1.keepShapeR_of_row2
#print axioms Ytosk.AT1.hKeepUpg_of_row2
