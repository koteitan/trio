import Ytosk.V3InvK
import Ytosk.V3AT1QnKeep

namespace Ytosk.AT1
open T Classical WfExQ1 WfExQ2 V3Main

/-- A same-row child with row 2 zero returns to its row-2-one parent. -/
theorem upg_of_shape {M : Mat} (hX : SInvX M) (hJ : RowJ M)
    {i c : Nat} (hc : c ∈ children M i) (he1 : entry M 1 c = entry M 1 i)
    (he2i : entry M 2 i = 1) (he2c : entry M 2 c = 0)
    (hn : c + 1 < M.length) (hn0 : entry M 0 i < entry M 0 (c + 1)) : upg M c = some i := by
  have S := hX.toSInv
  have hi1 : entry M 1 i ≠ 0 := by intro h; have := S.r12 i h; omega
  obtain ⟨a, ha⟩ := par1_exists S.e00 S.r01 (show 0 < entry M 1 i by omega)
  obtain ⟨p, hp⟩ := par0_of_anc (anc0_of_par M 1 a i ha) (Nat.ne_of_lt (par_lt M 1 i a ha))
  have hiM : i < M.length := by have := mem_children hc; omega
  have hip : i ∈ children M p := mem_children_iff.mpr ⟨hiM, hp⟩
  have hle := hJ i p (by omega) hp
  have hlt : entry M 1 p < entry M 1 i := by
    by_contra hnlt
    have he : entry M 1 i = entry M 1 p := by omega
    have hib : col M i = bump M p := by rw [entry_col M i, S.r0p i p hp, he, he2i]; rfl
    obtain ⟨_, hleaf, hlastc, hlasti⟩ := hX.loc.2.2.2 p i c hip hib hc (by omega)
    have hApn := anc0_next ((anc0_of_child hip).trans (anc0_of_child hc)) (by have := S.r0p i p hp; omega)
    have hAin := anc0_last_child hlasti hApn (by have := mem_children hc; omega) hn
    have hAcn := anc0_last_child hlastc hAin (by omega) hn
    have := anc0_leaf hleaf hAcn
    omega
  have hp1i : par M 1 i = some p := par1_of_child hp hlt
  have hp1c : par M 1 c = some p := par1_same_of_eq (mem_children hc).2 (mem_children_iff.mp hc).2 he1 hp1i
  have hp2 : entry M 2 p = 0 := by
    by_contra hn2
    have hp21 : entry M 2 p = 1 := by have := S.z2 p; omega
    have := S.z1c p i hp21 hip
    omega
  apply upg_of_anc_target hn (by omega) he2c hp1c hp1i
  · rw [entry_col M i, S.r0p i p hp, he1, he2i, hp2]
  · exact anc0_of_child hc
  · exact Nat.ne_of_lt (mem_children hc).1
  · rwa [← S.r0p i p hp]

def KeepShape (M : Mat) (ρ : Valn) : Prop :=
  ∀ i, i < M.length → ∀ (L : List Nat) (c : Nat) (R : List Nat), children M i = L ++ c :: R →
    Counted M i c → ∀ y, ρ.o c = psi (ρ.v i) y z → y ≠ z → lt (preState M ρ i L) y = true →
      (split y (psi (succ (ρ.v i)) z z)).2 = z →
        entry M 1 c = entry M 1 i ∧ entry M 2 i = 1 ∧ entry M 2 c = 0 ∧
          c + 1 < M.length ∧ entry M 0 i < entry M 0 (c + 1)

theorem keepUpg_of_shape {M : Mat} {ρ : Valn} (hX : SInvX M) (hJ : RowJ M)
    (hS : KeepShape M ρ) : KeepUpg M ρ := by
  intro i hi L c R hch hcnt y ho hy ht hl
  obtain ⟨h1, h2i, h2c, hn, hn0⟩ := hS i hi L c R hch hcnt y ho hy ht hl
  exact upg_of_shape hX hJ (by rw [hch]; simp) h1 h2i h2c hn hn0

/-- Only the lower bound on row 1 and row 2 of the parent remain. -/
def KeepShapeR (M : Mat) (ρ : Valn) : Prop :=
  ∀ i, i < M.length → ∀ (L : List Nat) (c : Nat) (R : List Nat), children M i = L ++ c :: R →
    Counted M i c → ∀ y, ρ.o c = psi (ρ.v i) y z → y ≠ z → lt (preState M ρ i L) y = true →
      (split y (psi (succ (ρ.v i)) z z)).2 = z →
        entry M 1 i ≤ entry M 1 c ∧ entry M 2 i = 1

theorem keepShape_of_R {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk) (hR0 : R0P M) (hZ2 : Z2 M)
    (hS : KeepShapeR M ρ) : KeepShape M ρ := by
  intro i hi L c R hch hcnt y ho hy ht hl
  have hc : c ∈ children M i := by rw [hch]; simp
  have hcM := (mem_children hc).2
  have hpc := (mem_children_iff.mp hc).2
  have hvc : ρ.v c = ρ.v i := by
    have he := o_cl_eq hC hG hcM
    rw [ho] at he
    exact (T.psi.inj he).1.symm
  have h1le : entry M 1 c ≤ entry M 1 i := by
    by_contra hn
    have hp1 : par M 1 c = some i := par1_of_child hpc (by omega)
    have hlt := v_par1_lt hC hG hR (rk false c) c i le_rfl hcM (by omega) hp1
    rw [hvc] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨h1ge, h2i⟩ := hS i hi L c R hch hcnt y ho hy ht hl
  have h1 : entry M 1 c = entry M 1 i := by omega
  have h2c : entry M 2 c = 0 := by
    by_contra hn
    have h21 : entry M 2 c = 1 := by have := hZ2 c; omega
    apply hcnt.1
    rw [entry_col M c, hR0 c i hpc, h1, h21]
    rfl
  have hnchild : children M c ≠ [] := by
    intro he
    have hoc := o_cl_eq hC hG hcM
    have hCL : CL M c = [] := by simp [CL, he]
    rw [hCL] at hoc
    have hzero : y = z := (T.psi.inj (ho.symm.trans hoc)).2.1
    exact hy hzero
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hnchild
  have hcd := anc0_of_child hd
  have hne : c ≠ d := Nat.ne_of_lt (mem_children hd).1
  have hnext := child_succ hcd hne
  have hn : c + 1 < M.length := by have := (mem_children hd).2; have := (mem_children hd).1; omega
  refine ⟨h1, h2i, h2c, hn, ?_⟩
  have h0next := hR0 (c + 1) c hnext
  have h0c := hR0 c i hpc
  omega

theorem keepUpg_of_shapeR {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk)
    (hSh : KeepShapeR M ρ) : KeepUpg M ρ := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  exact keepUpg_of_shape hX hJ (keepShape_of_R hC hG hR hX.r0p hX.z2 hSh)

def HKeepShapeR : Prop := ∀ M ρ rk, StepCtx3 M ρ rk → KeepShapeR M ρ

theorem hKeepUpg_of_shapeR (h : HKeepShapeR) : HKeepUpg := by
  intro M ρ rk C
  exact keepUpg_of_shapeR C.std C.ne C.I.cons C.I.good C.I.rank (h M ρ rk C)

end Ytosk.AT1

#print axioms Ytosk.AT1.upg_of_shape
#print axioms Ytosk.AT1.keepUpg_of_shape
#print axioms Ytosk.AT1.keepShape_of_R
#print axioms Ytosk.AT1.keepUpg_of_shapeR
#print axioms Ytosk.AT1.hKeepUpg_of_shapeR
