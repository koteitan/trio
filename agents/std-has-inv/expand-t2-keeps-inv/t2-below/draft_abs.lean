/-
**t2-below, the absorption part: only the columns whose bump term goes down (2026-11-15).**

`AbsAt M N ρ σ i` asks about the summands `t` of `v(P_1 i)` with `W_N(i) ≤ t < W_M(i)` (`W = bumpW`).  If `W_N(i)` is
not below `W_M(i)` there is no such summand, so `AbsAt` holds.  `NotBumpKidXU` follows from the old form
`NotBumpKidX` on the bad-shape columns (`notBumpKidXU_of`).  `T2BelowAbsAtW` is the residual in this form.
-/
import Ytosk.V3ABlwRel

namespace Ytosk.ABlw
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The absorption holds at a column whose bump term does not go down. -/
theorem absAt_of_not_lt {M N : Mat} {ρ σ : Valn} {i : Nat} (h : ¬ bumpW N σ i < bumpW M ρ i) :
    AbsAt M N ρ σ i := by
  intro q _ _ hqN hqM
  exact absurd (lt_of_le_of_lt (not_lt.mp hqN) hqM) h

/-- **Residual (absorption part, narrowed)**: `AbsWNxU` only at the columns with `W_N(i) < W_M(i)`, and the old form
`NotBumpKidX`. The seed facts and the facts of `q` are given. -/
def T2BelowAbsAtW (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ∀ n, 2 ≤ n →
    (∀ m, 1 ≤ m → m < n → ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ → Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ) →
    ∀ σ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ →
    (∀ b j, r + L ≤ j → j < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n).length → isOT (valB σ b j) = true) →
    σ.v r = ρ.v r →
    SeedFacts M (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) ρ σ r →
    (∀ q, par M 0 (r + L) = some q → q ≠ r → isOT (σ.o q) = true ∧
      (cvals (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ q).Pairwise
        (fun a b => b ≤ a)) →
    (∀ i, i < r + L → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 →
      bumpW (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ i <
        bumpW M ρ i →
      AbsAt M (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) ρ σ i ∨
      BadAbsShape M (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) ρ σ i ∨
      UpgAbsShape M (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) ρ σ i) ∧
    NotBumpKidX M (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n)
      (r + L) ρ σ

theorem t2BelowAbsAt_of_W {M : Mat} {ρ : Valn} (h : T2BelowAbsAtW M ρ) : T2BelowAbsAt M ρ := by
  intro r L hlen hr n hn hlow σ hCN hOT hvr hSeed hQ
  obtain ⟨hA, hNB⟩ := h r L hlen hr n hn hlow σ hCN hOT hvr hSeed hQ
  refine ⟨fun i hi h1 h2 => ?_, notBumpKidXU_of hNB⟩
  by_cases hW : bumpW (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ i <
      bumpW M ρ i
  · exact hA i hi h1 h2 hW
  · exact Or.inl (absAt_of_not_lt hW)

/-- **The input `hBXU2` of `translation_order_res30`** from the two narrowed residuals: `SeedRel` (with the decrease
of the counted children of `r` in the case C) and the absorption at the columns whose bump term goes down. -/
theorem t2Below_of_seedE_absW (hS : T2AtV3 (fun M ρ => T2BelowSeedAtE M ρ))
    (hA : T2AtV3 (fun M ρ => T2BelowAbsAtW M ρ)) : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ) :=
  t2Below_of_seedE_abs hS (fun M ρ rk C hz h2 => t2BelowAbsAt_of_W (hA M ρ rk C hz h2))

end Ytosk.ABlw

#print axioms Ytosk.ABlw.t2Below_of_seedE_absW
