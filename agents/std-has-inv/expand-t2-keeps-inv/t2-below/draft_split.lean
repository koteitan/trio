/-
**t2-below: the split of `T2BelowAtV3U2` into the seed part and the absorption part (2026-11-15).**

`T2BelowResXU2` has four groups.  The seed `p` is always `r` (`par0_q_t2`), the group of `q` is proved
(`q_group`, V3ABlwQ).  What remains:
- `T2BelowSeedAt`: the groups 1 and 2 at `r` (`RClaimU`, `REr`, `◁`, standard form, decrease of the counted children),
  with `v_N(r) = v_M(r)` given;
- `T2BelowAbsAt`: the group 4 (`AbsWNxU`, `NotBumpKidXU` with `bnd = x`), with the seed facts and the facts of `q`
  given as hypotheses.
`t2Below_of_seed_abs` derives the input `hBXU2` of `translation_order_res30` from these two.
-/
import Ytosk.V3ABlwQ

namespace Ytosk.ABlw
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The groups 1 and 2 of `T2BelowResXU2` at the seed `r`, for one valuation `σ` of `N`. -/
def SeedFacts (M N : Mat) (ρ σ : Valn) (r : Nat) : Prop :=
  ((∀ U : T → Prop, (∀ u, U u → PathLvA M ρ r u) → RClaimU U ρ σ r) ∧
    (∀ X X', ρ.o r = psi (ρ.v r) X z → σ.o r = psi (ρ.v r) X' z → X' ≠ X → REr X X')) ∧
  (Lhd z (σ.o r) (ρ.o r) ∧ isOT (σ.o r) = true ∧ (cvals N σ r).Pairwise (fun a b => b ≤ a))

/-- **Residual (seed part)**: `SeedFacts` at `r` in every `M[n]`, `n ≥ 2`; `v_N(r) = v_M(r)` is given. -/
def T2BelowSeedAt (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ∀ n, 2 ≤ n →
    (∀ m, 1 ≤ m → m < n → ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ → Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ) →
    ∀ σ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ →
    (∀ b j, r + L ≤ j → j < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n).length → isOT (valB σ b j) = true) →
    σ.v r = ρ.v r →
    SeedFacts M (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) ρ σ r

/-- **Residual (absorption part)**: the group 4 of `T2BelowResXU2`; the seed facts and the facts of `q` are given. -/
def T2BelowAbsAt (M : Mat) (ρ : Valn) : Prop :=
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
    AbsWNxU M (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n)
        (r + L) ρ σ ∧
      NotBumpKidXU M (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n)
        (r + L) ρ σ

/-- The seed of a step of type `t = 2` is `r`. -/
theorem seed_eq_r {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    {p : Nat} (hp : T2Seed M r L p) : p = r := by
  have I : Inv3W M ρ rk := coreW C.S C.I
  rcases hp with ⟨_, rfl⟩ | ⟨q, hq, hqr, hpq⟩
  · rfl
  · rw [par0_q_t2 C.std C.ne I hlen hr hq hqr] at hpq; exact (Option.some.inj hpq).symm

/-- **`T2BelowAtV3U2` at one step from the seed part and the absorption part.** -/
theorem t2BelowAtV3U2_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hS : T2BelowSeedAt M ρ) (hA : T2BelowAbsAt M ρ) : T2BelowAtV3U2 M ρ := by
  intro r L hlen hr n hn hlow σ hCN hOT
  obtain ⟨_, hvr⟩ := ctxN C hz h2 hlen hr hn hCN
  have hSeed := hS r L hlen hr n hn hlow σ hCN hOT hvr
  have hQ := q_group C hz h2 hlen hr hn hCN hOT
  obtain ⟨hAbs, hNB⟩ := hA r L hlen hr n hn hlow σ hCN hOT hvr hSeed hQ
  refine ⟨fun p hp => ?_, fun p hp => ?_, hQ, hAbs, hNB⟩
  · rw [seed_eq_r C hlen hr hp]; exact hSeed.1
  · rw [seed_eq_r C hlen hr hp]; exact hSeed.2

/-- **The input `hBXU2` of `translation_order_res30` from the seed part and the absorption part.** -/
theorem t2Below_of_seed_abs (hS : T2AtV3 (fun M ρ => T2BelowSeedAt M ρ))
    (hA : T2AtV3 (fun M ρ => T2BelowAbsAt M ρ)) : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ) :=
  fun M ρ rk C hz h2 => t2BelowAtV3U2_of C hz h2 (hS M ρ rk C hz h2) (hA M ρ rk C hz h2)

end Ytosk.ABlw

#print axioms Ytosk.ABlw.t2Below_of_seed_abs
