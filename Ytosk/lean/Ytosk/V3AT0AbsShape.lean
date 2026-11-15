/-
**The bad shape of `M` gives the bad shape of the pair `M`, `M[n]` at `t = 0`
（2026-11-16、agents/…/t0-absorb/abs-weak）。**

`BadAbsShape M N ρ σ i` の欄のうち `N = M[n]` と `σ` に触れるもの（`CL N i = []`、`CL N m = Lc ++ [i]`、`Lc` での `σ.o = ρ.o`、
`σ.v m = ρ.v m`）は、`M` だけの形 `BadShape1 M i`（`m = P_0 i = P_1 i`、`CL M i = []`、`CL M m = Lc ++ [i]`、`i` への上げなし）と
`i < r` から構造だけで出る（`badAbsShape_of_shape1`）:
- `i`・`m` の数える子は `N` でも同じ（`cl_N_eq`。`r` が `i` や `m` の子なら bump の子: そうでなければ `r` が数える子になる）。
- `Lc` の列は `i` より前の `m` の数える子で、`i` が後ろの数える子なので `o` は `x` に依存しない（`p1_dep`）。
- `m` は数える子 `i` を持つので `v(m)` は `x` に依存しない（`uncnt_of_depv`）。

- `T0AbsWeakRes4`: `T0AbsWeakRes3` の結論を「`BadShape1 M i`（`M` だけの主張）、またはすべての `n`・`σ` で `AbsAt` か `UpgAbsShape`」にした形。
- `t0AbsWeakRes3_of4`・`hT0_of_R4`。
-/
import Ytosk.V3AT0AbsDep

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW Ytosk.WfT2X Ytosk.WfQnE2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- A column beyond the matrix has no upgrade. -/
theorem upg_out {M : Mat} {j : Nat} (hj : M.length ≤ j) : upg M j = none := by
  have he : entry M 1 j = 0 := by
    unfold entry
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]
    split_ifs <;> rfl
  unfold upg
  rw [if_pos (Or.inl he)]

section
variable {M : Mat} {r L n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hp : par M 0 (r + L) = some r) (hn : 1 ≤ n)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  (he1 : entry M 1 (r + L) = 0) (he2 : entry M 2 (r + L) = 0) (hn2 : 2 ≤ n)
  {ρ σ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
  (hCN : Cons (TRIO.gexp M r L 0 0 n) σ)
include hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG hCN

/-- **The bad shape of `M` at a column before `r`** gives the bad shape of the pair `M`, `M[n]`. -/
theorem badAbsShape_of_shape1 {i : Nat} (hi : i < r)
    (hoffD : ∀ i, i < r → (¬ DepX M (r + L) true i → σ.o i = ρ.o i) ∧
      (¬ DepX M (r + L) false i → σ.v i = ρ.v i))
    (h : BadShape1 M i) : BadAbsShape M (TRIO.gexp M r L 0 0 n) ρ σ i := by
  classical
  obtain ⟨m, Lc, hp0, hp1, hcl, hclm, hup⟩ := h
  have hx : r + L + 1 = M.length := hlen
  have hmi : m < i := par_lt M 0 i m hp0
  have hiM : i ∈ CL M m := by rw [hclm]; simp
  have hic : i ∈ children M m := cl_mem_children hiM
  have hicnt : Counted M m i := by
    unfold CL at hiM; simpa using (List.mem_filter.mp hiM).2
  have hsort : (CL M m).Pairwise (· < ·) := by unfold CL; exact (children_sorted M m).filter _
  rw [hclm] at hsort
  have hLlt : ∀ d ∈ Lc, d < i := fun d hd => (List.pairwise_append.mp hsort).2.2 d hd i (by simp)
  -- if `r` is a child of `i` or of `m`, it is a bump child
  have hbi : par M 0 r = some i → col M r = bump M i := by
    intro hig
    by_contra hb
    have hcnt : Counted M i r := ⟨hb, by rw [not_topped_r hlen hL hp he2]; simp⟩
    have hri : r ∈ CL M i := by
      unfold CL
      exact List.mem_filter.mpr ⟨mem_children_iff.mpr ⟨by omega, hig⟩, by simpa using hcnt⟩
    rw [hcl] at hri; simp at hri
  have hbm : par M 0 r = some m → col M r = bump M m := by
    intro hmg
    by_contra hb
    have hcnt : Counted M m r := ⟨hb, by rw [not_topped_r hlen hL hp he2]; simp⟩
    have hrm : r ∈ CL M m := by
      unfold CL
      exact List.mem_filter.mpr ⟨mem_children_iff.mpr ⟨by omega, hmg⟩, by simpa using hcnt⟩
    rw [hclm] at hrm
    rcases List.mem_append.mp hrm with h | h
    · have := hLlt r h; omega
    · simp at h; omega
  refine ⟨m, Lc, hp0, hp1, hcl, ?_, hclm, ?_, ?_, ?_, ?_⟩
  · rw [cl_N_eq hlen hL hp hn hR0 hZ2 he2 hn2 hi hbi, hcl]
  · rw [cl_N_eq hlen hL hp hn hR0 hZ2 he2 hn2 (show m < r by omega) hbm, hclm]
  · intro d hd
    have hdi := hLlt d hd
    have hdM : d ∈ children M m := cl_mem_children (by rw [hclm]; exact List.mem_append_left _ hd)
    apply (hoffD d (by omega)).1
    intro hD
    exact p1_dep hx hR0 hZ2 hSD hZ1 hUAT hUAB he2 hp (by omega) hdM hic hdi hD hicnt
  · apply (hoffD m (by omega)).2
    intro hv
    exact uncnt_of_depv hx hR0 hZ2 hSD hZ1 hUAT hUAB he2 hp (by omega) hv hic hicnt
  · intro j
    by_cases hj : j < M.length
    · exact hup j hj
    · rw [upg_out (by omega)]; simp

end

/-- **Residual: where the drop-side absorption fails at a column whose `v` depends on `x`**, the matrix `M` has
the bad shape at that column, or, for every `n` and every valuation of `M[n]`, the absorption or the upgrade
shape holds. -/
def T0AbsWeakRes4 (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ i, i < r → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 → DepX M (r + L) false i →
    ¬ AbsDropAt M (r + L) ρ τ i → WkVA (τ.v i) (ρ.v i) → WCSP2 M ρ i (τ.v i) → CL M i = [] →
    BadShape1 M i ∨ ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ →
      AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ i ∨ UpgAbsShape M (TRIO.gexp M r L 0 0 n) ρ σ i

/-- **`T0AbsWeakRes3` at a step** from `T0AbsWeakRes4`. -/
theorem t0AbsWeakRes3_of4 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
    (he1 : entry M 1 (r + L) = 0) (h : T0AbsWeakRes4 M ρ r L) : T0AbsWeakRes3 M ρ r L := by
  intro τ hτ n hn2 σ hCN i hi h1 h2 hD hA hw1 hw2 hw3
  rcases h τ hτ i hi h1 h2 hD hA hw1 hw2 hw3 with hs | hr
  · right; left
    have S := C.S
    have I := C.I
    have IC := coreC C.S C.I
    have hDC := t0DropF2_step C hlen hL hp he1
    have K := t0NCtx2 IC hDC hlen hL hp he1 hn2 hCN
    have hx2 : entry M 2 (r + L) = 0 := S.r12 _ he1
    exact badAbsShape_of_shape1 hlen hL hp (by omega) S.r0p S.z2 S.sibDec S.z1c S.uat S.uab he1 hx2 hn2 I.cons
      I.good hCN hi K.offD hs
  · rcases hr n hn2 σ hCN with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')

/-- **Both `t = 0` inputs `hSeeds` and `hAbsU` of `translation_order_res30`** from the drop inputs, the two seed
residuals, and the absorption residual in the form with the bad shape of `M` alone. -/
theorem hT0_of_R4 (hDI : HDropInputsV3)
    (h2 : T0AtV3 (fun M ρ r L => T0SeedS2R2 M ρ r L))
    (h3 : T0AtV3 (fun M ρ r L => T0SeedS3R2 M ρ r L))
    (hw : T0AtV3 (fun M ρ r L => T0AbsWeakRes4 M ρ r L)) :
    T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ) ∧
    T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ) :=
  hT0_of_R3 hDI h2 h3
    (fun M ρ rk C r L hlen hL hp he1 => t0AbsWeakRes3_of4 C hlen hL hp he1 (hw M ρ rk C r L hlen hL hp he1))

end Ytosk.AT0

#print axioms Ytosk.AT0.badAbsShape_of_shape1
#print axioms Ytosk.AT0.t0AbsWeakRes3_of4
#print axioms Ytosk.AT0.hT0_of_R4
