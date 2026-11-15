/-
**The second field of the absorption input is structural（2026-11-15、agents/…/t0-absorb）。**

`NotBumpKidXU M N bnd ρ σ`（悪い列の親は bump の子でない）は、標準形の構造だけから出る。

- `notBumpKidX_struct`: 悪い列 `i`（`BdX`）は bump 型（行 2 が 0 でない）。親 `m` が `p` の bump の子なら、`RowJ` から
  `e1(p) = e1(m) ≤ e1(i)`、`BumpLeaf` から行 2 が 0 になり、矛盾。
- `notBumpKidXU_struct`: 上げの形の列とそれへ上げを持つ列は、形の欄が親について同じことを言っている（`notBumpKidXU_of`）。
- `t0NotBumpKid_step`: `StepCtx3` から `T0NotBumpKid`。未証明の補題は使わない。
- `hAbsU_of3`: `HDropInputsV3`・`T0BumpMono`・`T0AbsWeakRes2` から `hAbsU`。`hAbsU_of_mono_weak`: `T0BumpMono`・`T0AbsWeakRes` から。
-/
import Ytosk.V3AT0AbsWeak

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW Ytosk.WfT2X

set_option linter.unusedVariables false

/-- **The parent of a bad column is not a bump child**, from `RowJ` and `BumpLeaf`. -/
theorem notBumpKidX_struct {M N : Mat} {bnd : Nat} {ρ σ : Valn} (hJ : RowJ M) (hBL : BumpLeaf M) :
    NotBumpKidX M N bnd ρ σ := by
  intro i m p hi hm hp hb
  have h2 : entry M 2 i ≠ 0 := hi.2.2.1
  have hiM : i < M.length := by
    by_contra h
    exact h2 (entry_out (by omega) 2)
  have hmi : i ∈ children M m := mem_children_iff.mpr ⟨hiM, hm⟩
  have hmM : m < M.length := by have := par_lt M 0 i m hm; omega
  have hpm : m ∈ children M p := mem_children_iff.mpr ⟨hmM, hp⟩
  have he1m : entry M 1 m = entry M 1 p := by
    have h : col M m = (entry M 0 p + 1, entry M 1 p, 1) := hb
    exact e1_of_col h
  have he1 : entry M 1 p ≤ entry M 1 i := by
    have := hJ i m h2 hm
    omega
  exact h2 (hBL p m i hpm hb hmi he1).1

/-- **`NotBumpKidXU` holds on a matrix with `RowJ` and `BumpLeaf`.** -/
theorem notBumpKidXU_struct {M N : Mat} {bnd : Nat} {ρ σ : Valn} (hJ : RowJ M) (hBL : BumpLeaf M) :
    NotBumpKidXU M N bnd ρ σ :=
  notBumpKidXU_of (notBumpKidX_struct hJ hBL)

/-- **`T0NotBumpKid` at a step**: no open lemma. -/
theorem t0NotBumpKid_step {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (r L : Nat) :
    T0NotBumpKid M ρ r L :=
  fun _ _ _ _ => notBumpKidXU_struct (sInvXJ_std C.std C.ne).2 (sInvXJ_std C.std C.ne).1.loc.2.2.2

/-- **The hypothesis `hAbsU` of `translation_order_res30`** from the monotonicity of the bump term and the residual
at the columns where the drop-side absorption fails. -/
theorem hAbsU_of_mono_weak
    (hm : T0AtV3 (fun M _ r L => T0BumpMono M r L))
    (hw : T0AtV3 (fun M ρ r L => T0AbsWeakRes M ρ r L)) :
    T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ) :=
  hAbsU_of hm hw (fun M ρ rk C r L _ _ _ _ => t0NotBumpKid_step C r L)

/-- **`hAbsU`** from the drop inputs, the monotonicity of the bump term and the narrowed residual. -/
theorem hAbsU_of3 (hDI : HDropInputsV3)
    (hm : T0AtV3 (fun M _ r L => T0BumpMono M r L))
    (hw : T0AtV3 (fun M ρ r L => T0AbsWeakRes2 M ρ r L)) :
    T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ) :=
  hAbsU_of2 hDI hm hw (fun M ρ rk C r L _ _ _ _ => t0NotBumpKid_step C r L)

end Ytosk.AT0

#print axioms Ytosk.AT0.notBumpKidXU_struct
#print axioms Ytosk.AT0.hAbsU_of_mono_weak
#print axioms Ytosk.AT0.hAbsU_of3
