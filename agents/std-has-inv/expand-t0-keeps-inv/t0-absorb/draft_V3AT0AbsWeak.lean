/-
**What the drop inputs give at a column where the drop-side absorption fails（2026-11-15、agents/…/t0-absorb/abs-weak）。**

`t = 0`、`i < r` が bump 型の列で、落とす側の吸収 `AbsDropAt M x ρ τ i` が破れるとする。落とす補題の入力 `ab`
（`BumpAbsCB2`、`HDropInputsV3` の欄。`t = 0` では `v(x) = 0` なので前提は成り立つ）から:

- `weak_of_absDrop_fail`: `i` で `PV2` の弱い道が成り立つ: `WkVA (v_T(i)) (v_M(i))`、`WCSP2 M ρ i (v_T(i))`、かつ `i` は `M` で数える子を
  持たない（`CL M i = []`。`CntX` のほかの選択肢は `i = x − 1` か、`x` が `i` の数える子であることを要する）。
- `T0AbsWeakRes2`: `T0AbsWeakRes` に、この 3 つを前件として足した残り。
- `hAbsU_of2`: `HDropInputsV3`・`T0BumpMono`・`T0AbsWeakRes2`・`T0NotBumpKid` から `hAbsU`。
-/
import Ytosk.V3AT0BumpMono

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW Ytosk.WfT2X

set_option linter.unusedVariables false

/-- **Where the drop-side absorption fails at `i < r`, the weak route of `PV2` holds at `i`** and `i` has no counted
child in `M`. -/
theorem weak_of_absDrop_fail {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
    (he1 : entry M 1 (r + L) = 0) (R : DropInputsV3 M ρ rk) {i : Nat} (hi : i < r)
    (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0)
    (hA : ¬ AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) i) :
    WkVA ((drop1 M (r + L) rk).v i) (ρ.v i) ∧ WCSP2 M ρ i ((drop1 M (r + L) rk).v i) ∧ CL M i = [] := by
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hvx : ρ.v (r + L) = z := by
    rw [(C.I.cons (r + L) (by omega)).2]; unfold vRhs; rw [if_pos he1]
  have hab : BumpAbsCB2 M (r + L) ρ := by
    have h := R.ab
    rwa [show M.length - 1 = r + L from by omega] at h
  rcases hab _ I1.cons i h1 h2 (fun _ _ _ _ => hvx) (Or.inr (Or.inr hvx)) with hA' | ⟨hw, hc, hcx⟩
  · exact absurd hA' hA
  · refine ⟨hw, hc, ?_⟩
    have hno : ∀ c ∈ children M i, ¬ Counted M i c := by
      rcases hcx with h | ⟨_, _, k, W, hk, _⟩ | ⟨h, _, _⟩
      · exact h
      · omega
      · intro c hc hcnt
        have hcx' := h c hc hcnt
        have hpc := (mem_children_iff.mp hc).2
        rw [show c = r + L by omega, hp] at hpc
        have := Option.some.inj hpc
        omega
    unfold CL
    rw [List.filter_eq_nil_iff]
    intro c hc
    simpa using hno c hc

/-- **Residual: `T0AbsWeakRes` with the weak route as premises.** -/
def T0AbsWeakRes2 (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ →
    ∀ i, i < r → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 → ¬ AbsDropAt M (r + L) ρ τ i →
      WkVA (τ.v i) (ρ.v i) → WCSP2 M ρ i (τ.v i) → CL M i = [] →
      AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ i ∨ BadAbsShape M (TRIO.gexp M r L 0 0 n) ρ σ i ∨
        UpgAbsShape M (TRIO.gexp M r L 0 0 n) ρ σ i

/-- **`T0AbsWU` at a step** from the drop inputs, the monotonicity and the narrowed residual. -/
theorem t0AbsWU_of2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
    (he1 : entry M 1 (r + L) = 0) (R : DropInputsV3 M ρ rk)
    (hm : T0BumpMono M r L) (hw : T0AbsWeakRes2 M ρ r L) (hk : T0NotBumpKid M ρ r L) :
    T0AbsWU M r L ρ := by
  intro n hn σ hCN
  have I1 := C.pre (r + L) (by omega) (by omega)
  refine ⟨fun i hi h1 h2 => ?_, hk n hn σ hCN⟩
  by_cases hA : AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) i
  · exact Or.inl (absAt_of_drop_mono hA (hm _ I1.cons n hn σ hCN i hi h1 h2))
  · obtain ⟨hw1, hw2, hw3⟩ := weak_of_absDrop_fail C hlen hL hp he1 R hi h1 h2 hA
    exact hw _ I1.cons n hn σ hCN i hi h1 h2 hA hw1 hw2 hw3

/-- **The hypothesis `hAbsU` of `translation_order_res30`** from the drop inputs and three residuals. -/
theorem hAbsU_of2 (hDI : HDropInputsV3)
    (hm : T0AtV3 (fun M _ r L => T0BumpMono M r L))
    (hw : T0AtV3 (fun M ρ r L => T0AbsWeakRes2 M ρ r L))
    (hk : T0AtV3 (fun M ρ r L => T0NotBumpKid M ρ r L)) :
    T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ) :=
  fun M ρ rk C r L hlen hL hp he1 =>
    t0AbsWU_of2 C hlen hL hp he1 (hDI M ρ rk C.std C.ne (by omega) C.I)
      (hm M ρ rk C r L hlen hL hp he1) (hw M ρ rk C r L hlen hL hp he1) (hk M ρ rk C r L hlen hL hp he1)

end Ytosk.AT0

#print axioms Ytosk.AT0.weak_of_absDrop_fail
#print axioms Ytosk.AT0.hAbsU_of2
