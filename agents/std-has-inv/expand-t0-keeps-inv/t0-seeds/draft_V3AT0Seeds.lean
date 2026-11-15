/-
**`T0SeedsN` at every step from its two `v` fields S2 and S3（2026-11-15、agents/…/t0-seeds）。**

`translation_order_res30` の仮定 `hSeeds`（`T0AtV3 (… T0SeedsN …)`）を、S1 を証明済みの `t0_S1_step`（V3AT0S1）で埋めて、
残りの 2 つの欄だけから出す。

- `T0SeedS2 M ρ r L`: `r` が `g = P_0(r)` の bump の子のとき、すべての `N = M[n]`（`n ≥ 2`）で `v_N(g) ◁ v_M(g)`。
- `T0SeedS3 M ρ r L`: `g` が `p = P_0(g)` の bump の子のとき、すべての `N = M[n]` で `v_N(p) ◁ v_M(p)`。
- `hSeeds_of_S2_S3`: この 2 つ（どちらも `T0AtV3` の形）から `hSeeds` の型そのもの。
-/
import Ytosk.V3AT0S1

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main

/-- **The field S2 of `T0SeedsN`**: `r` is the bump child of `g = P_0(r)`; `v(g)` drops by `◁` in every `M[n]`. -/
def T0SeedS2 (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ → ∀ g, par M 0 r = some g →
    col M r = bump M g → entry M 1 g ≠ 0 → entry M 2 g ≠ 0 → Lhd z (σ.v g) (ρ.v g)

/-- **The field S3 of `T0SeedsN`**: `g = P_0(r)` is the bump child of `pp = P_0(g)`; `v(pp)` drops by `◁` in every
`M[n]`. -/
def T0SeedS3 (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ → ∀ g, par M 0 r = some g →
    ∀ pp, par M 0 g = some pp → entry M 1 pp ≠ 0 → entry M 2 pp ≠ 0 → col M g = bump M pp →
      Lhd z (σ.v pp) (ρ.v pp)

/-- **`T0SeedsN` at one step** from S2 and S3 (S1 is `t0_S1_step`). -/
theorem t0SeedsN_of_S2_S3 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
    (he1 : entry M 1 (r + L) = 0) (h2 : T0SeedS2 M ρ r L) (h3 : T0SeedS3 M ρ r L) :
    ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ := by
  intro n hn σ hCN g hg
  exact ⟨t0_S1_step C hlen hL hp he1 hn hCN g hg, h2 n hn σ hCN g hg, h3 n hn σ hCN g hg⟩

/-- **The hypothesis `hSeeds` of `translation_order_res30`** from the two fields S2 and S3. -/
theorem hSeeds_of_S2_S3
    (h2 : T0AtV3 (fun M ρ r L => T0SeedS2 M ρ r L))
    (h3 : T0AtV3 (fun M ρ r L => T0SeedS3 M ρ r L)) :
    T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ) :=
  fun M ρ rk C r L hlen hL hp he1 =>
    t0SeedsN_of_S2_S3 C hlen hL hp he1 (h2 M ρ rk C r L hlen hL hp he1) (h3 M ρ rk C r L hlen hL hp he1)

end Ytosk.AT0

#print axioms Ytosk.AT0.hSeeds_of_S2_S3
