/-
**t2-below, the seed part, case sv: the equation `SVFs` in two parts (2026-11-16).**

`SVFs2`: with `X` the argument of `o_M(r)` and `X₁` the argument of `o(r)` in `M.take x`,
- base: `X₁ = fs X m` for a natural number `m` (dropping the last column gives the `m`-th member of the fundamental
  sequence of `X`);
- shift: `σ(fs X j) = fs X (j+1)` for every `j ≥ m`, `σ = sh V (V+1)` (a statement about the term `X` and `V` only);
- side: for `j > m` the index is in range and `fs X j` is not `X` without its last summand.
By induction `σ^k(X₁) = fs X (m+k)`, which is `SVFs`.
`T2BelowSeedAtI` is the seed residual with `SVFs2` in the case sv; `t2Below_of_seedI_absW` is the entry.
-/
import Ytosk.V3ABlwFsN

namespace Ytosk.ABlw
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **Residual (seed part, case sv), two parts**: the base and the shift of the fundamental sequence. -/
def SVFs2 (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ X, ρ.o r = psi (ρ.v r) X z → ∃ m,
    t2X1 M r L τ = fs X (natT m) ∧
    (∀ j, m ≤ j → sh (ρ.v r) (succ (ρ.v r)) (fs X (natT j)) = fs X (natT (j + 1))) ∧
    (∀ j, m < j → ValidLt X (natT j) ∧ fs X (natT j) ≠ init X)

theorem svFs_of_2 {M : Mat} {ρ : Valn} {r L : Nat} (h : SVFs2 M ρ r L) : SVFs M ρ r L := by
  intro τ hτ X hX k hk
  obtain ⟨m, hb, hs, hside⟩ := h τ hτ X hX
  have key : ∀ k, svIt M ρ r L τ k = fs X (natT (m + k)) := by
    intro k
    induction k with
    | zero => exact hb
    | succ k ih =>
      show sh (ρ.v r) (succ (ρ.v r)) (svIt M ρ r L τ k) = fs X (natT (m + k + 1))
      rw [ih]
      exact hs (m + k) (Nat.le_add_right m k)
  refine ⟨m + k, (hside (m + k) (by omega)).1, key k, ?_⟩
  rw [key k]
  exact (hside (m + k) (by omega)).2

/-- **Residual (seed part)**: `SVFs2` in the case sv; outside it `SeedRelN` at `r` in every `M[n]`, and the decrease
of the counted children of `r` in the case C. -/
def T2BelowSeedAtI (M : Mat) (ρ : Valn) : Prop :=
  (∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → T2SVCase M r L → SVFs2 M ρ r L) ∧
  (∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ¬ T2SVCase M r L → ∀ n, 2 ≤ n →
    (∀ m, 1 ≤ m → m < n → ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ → Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ) →
    ∀ σ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ →
    (∀ b j, r + L ≤ j → j < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n).length → isOT (valB σ b j) = true) →
    σ.v r = ρ.v r →
    SeedRelN ρ σ r ∧ (T2CCase M r L → (cvals (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n) σ r).Pairwise (fun a b => b ≤ a)))

theorem t2BelowSeedAtH_of_I {M : Mat} {ρ : Valn} (h : T2BelowSeedAtI M ρ) : T2BelowSeedAtH M ρ :=
  ⟨fun r L hlen hr hsv => svFs_of_2 (h.1 r L hlen hr hsv), h.2⟩

/-- **The input `hBXU2` of `translation_order_res30`** from the seed part (`SVFs2` in the case sv, `SeedRelN` outside
it, the decrease of the counted children of `r` in the case C) and the absorption part. -/
theorem t2Below_of_seedI_absW (hS : T2AtV3 (fun M ρ => T2BelowSeedAtI M ρ))
    (hA : T2AtV3 (fun M ρ => T2BelowAbsAtW M ρ)) : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ) :=
  t2Below_of_seedH_absW (fun M ρ rk C hz h2 => t2BelowSeedAtH_of_I (hS M ρ rk C hz h2)) hA

end Ytosk.ABlw

#print axioms Ytosk.ABlw.svFs_of_2
#print axioms Ytosk.ABlw.t2Below_of_seedI_absW
