/-
**The absorption residual of `t = 0` only at the columns whose `v` depends on `x`
（2026-11-16、agents/…/t0-absorb/abs-weak）。**

`N = M[n]`。bump 型の列 `i < r` で `v(i)` が `x` に依存しない（`¬ DepX M x false i`）なら、`i` の bump 項は `N` と `M` で同じ
（`bumpW_N_eq_nodep`）: `i` の bump の子の下の列の `o` は `x` に依存せず、`i = g` のときは `r` が `g` の bump の子でないので
写しの根の項は 0。bump 項が同じなら `AbsAt M N i` の窓 `[W_N, W_M)` は空（`absAt_of_bumpW_eq`）。

- `T0AbsWeakRes3`: `T0AbsWeakRes2` に前件 `DepX M x false i` を足した形。
- `t0AbsWeakRes2_of3`: `StepCtx3` のもとで `T0AbsWeakRes3` から `T0AbsWeakRes2`。
- `hT0_of_R3`: `HDropInputsV3`・`T0SeedS2R2`・`T0SeedS3R2`・`T0AbsWeakRes3` から `hSeeds` と `hAbsU`。
-/
import Ytosk.V3AT0AbsFin

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW Ytosk.WfT2X

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **The absorption at a column whose bump term is the same in `N` and in `M`**: the window is empty. -/
theorem absAt_of_bumpW_eq {M N : Mat} {ρ σ : Valn} {i : Nat} (h : bumpW N σ i = bumpW M ρ i) :
    AbsAt M N ρ σ i :=
  fun q _ _ hn hlt => absurd (by rw [h]; exact hlt) hn

section
variable {M : Mat} {r L n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hp : par M 0 (r + L) = some r) (hn : 1 ≤ n)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  (he1 : entry M 1 (r + L) = 0) (he2 : entry M 2 (r + L) = 0) (hn2 : 2 ≤ n)
  {ρ σ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
  (hCN : Cons (TRIO.gexp M r L 0 0 n) σ)
include hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG hCN

/-- **The bump term of a bump-type column before `r` whose `v` does not depend on `x`** is the same in `M[n]`
and in `M`. -/
theorem bumpW_N_eq_nodep {i : Nat} (hi : i < r)
    (hoffD : ∀ i, i < r → (¬ DepX M (r + L) true i → σ.o i = ρ.o i) ∧
      (¬ DepX M (r + L) false i → σ.v i = ρ.v i))
    (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0) (hnd : ¬ DepX M (r + L) false i) :
    bumpW (TRIO.gexp M r L 0 0 n) σ i = bumpW M ρ i := by
  have hx : r + L + 1 = M.length := hlen
  have hlN := lenN0 hlen hn (M := M) (L := L)
  have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L hn
  have hDr : DepX M (r + L) true r := depLike_r hlen hL hp he2 (depLike_depX M (r + L))
  have hxr : r + L ∈ children M r := mem_children_iff.mpr ⟨by omega, hp⟩
  -- a child `c < r` of `i` has the same bump term
  have hterm : ∀ c ∈ children M i, c < r →
      bumpTerm (TRIO.gexp M r L 0 0 n) σ i c = bumpTerm M ρ i c := by
    intro c hc hcr
    unfold bumpTerm
    rw [col_pre0 hlen hL hp hn (by omega), bump_pre0 hlen hL hp hn (by omega)]
    by_cases hcb : col M c = bump M i
    · rw [if_pos hcb, if_pos hcb]
      have hcg : par M 0 r ≠ some c := by
        intro hcg
        exact hnd (DepX.vbump h1 h2 hc hcb (mem_children_iff.mpr ⟨by omega, hcg⟩) hDr)
      rw [children_pre0 hlen hL hp hn hcr hcg]
      congr 2
      apply List.map_congr_left
      intro k hk
      have hkr := children_lt_r hlen hL hp hcr hcg hk
      exact (hoffD k hkr).1 (fun hdk => hnd (DepX.vbump h1 h2 hc hcb hk hdk))
    · rw [if_neg hcb, if_neg hcb]
  unfold bumpW
  by_cases hig : par M 0 r = some i
  · -- `i = g`: `r` is not a bump child of `g`, and the roots of the copies give the term `0`
    have hri : r ∈ children M i := mem_children_iff.mpr ⟨by omega, hig⟩
    have hrb : col M r ≠ bump M i := fun hrb => hnd (DepX.vbump h1 h2 hri hrb hxr DepX.leaf)
    rw [children_g0 hlen hL hp hn hig, List.map_append]
    have hA : (children M i).map (bumpTerm (TRIO.gexp M r L 0 0 n) σ i) =
        (children M i).map (bumpTerm M ρ i) := by
      apply List.map_congr_left
      intro c hc
      have hcle := children_g_le hlen hL hp hig hc
      rcases Nat.lt_or_ge c r with hcr | hcr
      · exact hterm c hc hcr
      · have hce : c = r := by omega
        rw [hce]
        unfold bumpTerm
        rw [col_pre0 hlen hL hp hn (by omega), bump_pre0 hlen hL hp hn (by omega), if_neg hrb, if_neg hrb]
    have hZ : ∀ t ∈ ((List.range (n - 1)).map (fun k => r + (k + 1) * L)).map
        (bumpTerm (TRIO.gexp M r L 0 0 n) σ i), t = z := by
      intro t ht
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
      have hk' := List.mem_range.mp hk
      have hcol : col (TRIO.gexp M r L 0 0 n) (r + (k + 1) * L) = col M r := by
        have := col_copy0 hlen (k := k + 1) (q := 0) (by omega) hL (M := M) (n := n)
        simpa using this
      unfold bumpTerm
      rw [hcol, bump_pre0 hlen hL hp hn (by omega), if_neg hrb]
    rw [hA]
    congr 1
    rw [← List.cons_append]
    exact SumComps.sumN_append_zeros (fun q hq => by
      rcases List.mem_cons.mp hq with h | h
      · rw [h]; rfl
      · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
        exact isOT_bumpTerm_loc (fun _ e he => hG.ot_o e (mem_children he).2)) hZ
  · rw [children_pre0 hlen hL hp hn hi hig]
    congr 3
    apply List.map_congr_left
    intro c hc
    exact hterm c hc (children_lt_r hlen hL hp hi hig hc)

end

/-- **Residual: `T0AbsWeakRes2` at the columns whose `v` depends on `x`.** -/
def T0AbsWeakRes3 (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ →
    ∀ i, i < r → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 → DepX M (r + L) false i →
      ¬ AbsDropAt M (r + L) ρ τ i → WkVA (τ.v i) (ρ.v i) → WCSP2 M ρ i (τ.v i) → CL M i = [] →
      AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ i ∨ BadAbsShape M (TRIO.gexp M r L 0 0 n) ρ σ i ∨
        UpgAbsShape M (TRIO.gexp M r L 0 0 n) ρ σ i

/-- **`T0AbsWeakRes2` at a step** from the residual at the columns whose `v` depends on `x`. -/
theorem t0AbsWeakRes2_of3 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
    (he1 : entry M 1 (r + L) = 0) (h : T0AbsWeakRes3 M ρ r L) : T0AbsWeakRes2 M ρ r L := by
  intro τ hτ n hn2 σ hCN i hi h1 h2 hA hw1 hw2 hw3
  by_cases hD : DepX M (r + L) false i
  · exact h τ hτ n hn2 σ hCN i hi h1 h2 hD hA hw1 hw2 hw3
  · left
    have S := C.S
    have I := C.I
    have IC := coreC C.S C.I
    have hDC := t0DropF2_step C hlen hL hp he1
    have K := t0NCtx2 IC hDC hlen hL hp he1 hn2 hCN
    have hx2 : entry M 2 (r + L) = 0 := S.r12 _ he1
    exact absAt_of_bumpW_eq (bumpW_N_eq_nodep hlen hL hp (by omega) S.r0p S.z2 S.sibDec S.z1c S.uat S.uab he1 hx2
      hn2 I.cons I.good hCN hi K.offD h1 h2 hD)

/-- **Both `t = 0` inputs `hSeeds` and `hAbsU` of `translation_order_res30`** from the drop inputs, the two seed
residuals, and the absorption residual at the columns whose `v` depends on `x`. -/
theorem hT0_of_R3 (hDI : HDropInputsV3)
    (h2 : T0AtV3 (fun M ρ r L => T0SeedS2R2 M ρ r L))
    (h3 : T0AtV3 (fun M ρ r L => T0SeedS3R2 M ρ r L))
    (hw : T0AtV3 (fun M ρ r L => T0AbsWeakRes3 M ρ r L)) :
    T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ) ∧
    T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ) :=
  hT0_of_R2 hDI h2 h3
    (fun M ρ rk C r L hlen hL hp he1 => t0AbsWeakRes2_of3 C hlen hL hp he1 (hw M ρ rk C r L hlen hL hp he1))

end Ytosk.AT0

#print axioms Ytosk.AT0.bumpW_N_eq_nodep
#print axioms Ytosk.AT0.t0AbsWeakRes2_of3
#print axioms Ytosk.AT0.hT0_of_R3
