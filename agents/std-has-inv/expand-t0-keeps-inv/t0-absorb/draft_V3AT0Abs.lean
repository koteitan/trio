/-
**The absorption input of `t = 0` from the drop side and the monotonicity of the bump term
（2026-11-15、agents/…/t0-absorb）。**

`T0AbsWU M r L ρ`（`translation_order_res30` の仮定 `hAbsU`）の第 1 欄は、`r` より前の bump 型の列 `i` ごとに
`AbsAt M N i ∨ BadAbsShape ∨ UpgAbsShape`（`N = M[n]`）。`AbsAt` は `v(P_1 i)` の加数 `q` で
`W_N(i) ≤ q < W_M(i)`（`W` = `bumpW`）のものが `q ◁ W_M(i)` を満たすこと。

- `AbsDropAt M x ρ τ i`: 落とす側の吸収。`T = M.take x`（付値 `τ`）で `W_T(i) ≤ q < W_M(i)` の加数が `q ◁ W_M(i)`。
- `absAt_of_drop_mono`: `AbsDropAt` と `W_T(i) ≤ W_N(i)` から `AbsAt M N i`（窓 `[W_N, W_M)` は `[W_T, W_M)` の中）。
- 残り:
  - `T0BumpMono M r L`（V3T0AbW、既存の定義）: `i < r` の bump 型の列で `W_T(i) ≤ W_N(i)`。
  - `T0AbsWeakRes M ρ r L`: 落とす側の吸収が破れる列でだけ、`AbsAt ∨ BadAbsShape ∨ UpgAbsShape`。
  - `T0NotBumpKid M ρ r L`: 第 2 欄 `NotBumpKidXU` そのもの。
- `t0AbsWU_of`・`hAbsU_of`: 3 つの残りから `T0AbsWU`・`hAbsU`。
- 種の列（t0-seeds の `T0SeedAbsG`・`T0SeedAbsP`）: `T0BumpMono` と種の列での `AbsDropAt`（`T0SeedAbsDropG`・`T0SeedAbsDropP`）から
  （`t0SeedAbsG_of`・`t0SeedAbsP_of`）。
-/
import Ytosk.V3AT0S23
import Ytosk.V3T0CarrierAbsU
import Ytosk.V3T0AbW

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW Ytosk.WfT2X

/-- **The drop-side absorption at a column `i`**: the summands of `v(P_1 i)` that survive the bump term of
`M.take x` and lie below the bump term of `M` are `◁` it. -/
def AbsDropAt (M : Mat) (x : Nat) (ρ τ : Valn) (i : Nat) : Prop :=
  ∀ q ∈ summands (vOpt ρ (par M 1 i)), ¬ q < bumpW (M.take x) τ i → q < bumpW M ρ i →
    Lhd z q (bumpW M ρ i)

/-- **`AbsAt M N i` from the drop side and the monotonicity `W_T(i) ≤ W_N(i)`.** -/
theorem absAt_of_drop_mono {M N : Mat} {x i : Nat} {ρ τ σ : Valn} (hA : AbsDropAt M x ρ τ i)
    (hm : bumpW (M.take x) τ i ≤ bumpW N σ i) : AbsAt M N ρ σ i :=
  fun q hq _ hn hlt => hA q hq (fun h' => hn (lt_of_lt_of_le h' hm)) hlt

/-- **Residual: where the drop-side absorption fails**, the absorption in `M[n]` or one of the two shapes. -/
def T0AbsWeakRes (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ →
    ∀ i, i < r → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 → ¬ AbsDropAt M (r + L) ρ τ i →
      AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ i ∨ BadAbsShape M (TRIO.gexp M r L 0 0 n) ρ σ i ∨
        UpgAbsShape M (TRIO.gexp M r L 0 0 n) ρ σ i

/-- **Residual: the second field of `T0AbsWU`** (the parent of a bad column is not a bump child). -/
def T0NotBumpKid (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ → NotBumpKidXU M (TRIO.gexp M r L 0 0 n) r ρ σ

/-- **`T0AbsWU` at a step** from the monotonicity of the bump term and the two residuals. -/
theorem t0AbsWU_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hm : T0BumpMono M r L) (hw : T0AbsWeakRes M ρ r L) (hk : T0NotBumpKid M ρ r L) :
    T0AbsWU M r L ρ := by
  intro n hn σ hCN
  have I1 := C.pre (r + L) (by omega) (by omega)
  refine ⟨fun i hi h1 h2 => ?_, hk n hn σ hCN⟩
  by_cases hA : AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) i
  · exact Or.inl (absAt_of_drop_mono hA (hm _ I1.cons n hn σ hCN i hi h1 h2))
  · exact hw _ I1.cons n hn σ hCN i hi h1 h2 hA

/-- **The hypothesis `hAbsU` of `translation_order_res30`** from the three residuals. -/
theorem hAbsU_of
    (hm : T0AtV3 (fun M _ r L => T0BumpMono M r L))
    (hw : T0AtV3 (fun M ρ r L => T0AbsWeakRes M ρ r L))
    (hk : T0AtV3 (fun M ρ r L => T0NotBumpKid M ρ r L)) :
    T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ) :=
  fun M ρ rk C r L hlen hL hp he1 =>
    t0AbsWU_of C hlen hL (hm M ρ rk C r L hlen hL hp he1) (hw M ρ rk C r L hlen hL hp he1)
      (hk M ρ rk C r L hlen hL hp he1)

/-! ## 種の列 -/

/-- **Residual: the drop-side absorption at the seed column of S2** (`r` the bump child of `g`). -/
def T0SeedAbsDropG (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ g, par M 0 r = some g → col M r = bump M g → entry M 1 g ≠ 0 →
    entry M 2 g ≠ 0 → AbsDropAt M (r + L) ρ τ g

/-- **Residual: the drop-side absorption at the seed column of S3** (`g` the bump child of `pp`). -/
def T0SeedAbsDropP (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ g, par M 0 r = some g → ∀ pp, par M 0 g = some pp → entry M 1 pp ≠ 0 →
    entry M 2 pp ≠ 0 → col M g = bump M pp → AbsDropAt M (r + L) ρ τ pp

/-- **`T0SeedAbsG`** from the monotonicity and the drop side at `g`. -/
theorem t0SeedAbsG_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hm : T0BumpMono M r L) (hd : T0SeedAbsDropG M ρ r L) : T0SeedAbsG M ρ r L := by
  intro n hn σ hCN g hg hjb h1 h2
  have I1 := C.pre (r + L) (by omega) (by omega)
  exact absAt_of_drop_mono (hd _ I1.cons g hg hjb h1 h2)
    (hm _ I1.cons n hn σ hCN g (par_lt M 0 r g hg) h1 h2)

/-- **`T0SeedAbsP`** from the monotonicity and the drop side at `pp`. -/
theorem t0SeedAbsP_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hm : T0BumpMono M r L) (hd : T0SeedAbsDropP M ρ r L) : T0SeedAbsP M ρ r L := by
  intro n hn σ hCN g hg pp hpg h1 h2 hjb
  have I1 := C.pre (r + L) (by omega) (by omega)
  exact absAt_of_drop_mono (hd _ I1.cons g hg pp hpg h1 h2 hjb)
    (hm _ I1.cons n hn σ hCN pp (lt_trans (par_lt M 0 g pp hpg) (par_lt M 0 r g hg)) h1 h2)

end Ytosk.AT0

#print axioms Ytosk.AT0.hAbsU_of
#print axioms Ytosk.AT0.t0SeedAbsG_of
#print axioms Ytosk.AT0.t0SeedAbsP_of
