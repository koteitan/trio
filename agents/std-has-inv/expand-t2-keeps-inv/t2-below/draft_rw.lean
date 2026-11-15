/-
**t2-below, the seed part: `RClaimU` at the seed is needed only under a rewriting frame (2026-11-15).**

`PathLvA M ρ r u` holds only if `r` is the last counted child of some `k` whose frame at `r` triggers in `M`
(`RwAbove M ρ r`).  Otherwise no set `U` of path levels of `r` has an element, and `RClaimU U ρ σ r` holds vacuously.
`T2BelowSeedAtD` is `T2BelowSeedAtC` with `RClaimU` asked only under `RwAbove`; `t2Below_of_seedD_abs` is the entry.
-/
import Ytosk.V3ABlwDec

namespace Ytosk.ABlw
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- `r` is the last counted child of some `k`, and the frame of `k` at `r` rewrites in `M`. -/
def RwAbove (M : Mat) (ρ : Valn) (r : Nat) : Prop :=
  ∃ k Lc s y, CL M k = Lc ++ [r] ∧ ρ.o r = psi s y z ∧
    lt (spArg (ρ.v k) z (sumN (Lc.map ρ.o))) y = true ∧ lt (psi (ρ.v k) z z) (psi s y z) = true

theorem rwAbove_of_pathLvA {M : Mat} {ρ : Valn} {c : Nat} {u : T} (h : PathLvA M ρ c u) : RwAbove M ρ c := by
  cases h with
  | top h1 h2 h3 => exact ⟨_, _, _, _, h1, h2, h3.1, h3.2⟩
  | step h1 h2 h3 _ => exact ⟨_, _, _, _, h1, h2, h3.1, h3.2⟩

/-- Without a rewriting frame above `r`, `RClaimU` at `r` holds for every set of path levels. -/
theorem rclaimU_vacuous {M : Mat} {ρ σ : Valn} {r : Nat} (hno : ¬ RwAbove M ρ r)
    (U : T → Prop) (hU : ∀ u, U u → PathLvA M ρ r u) : RClaimU U ρ σ r := by
  intro p y y' q _ _ _ _ u hu
  exact absurd (rwAbove_of_pathLvA (hU u hu)) hno

/-- The seed facts: `RClaimU` only under a rewriting frame above `r`, the decrease only in the case C. -/
def SeedFactsD (M N : Mat) (ρ σ : Valn) (r L : Nat) : Prop :=
  ((RwAbove M ρ r → ∀ U : T → Prop, (∀ u, U u → PathLvA M ρ r u) → RClaimU U ρ σ r) ∧
    (∀ X X', ρ.o r = psi (ρ.v r) X z → σ.o r = psi (ρ.v r) X' z → X' ≠ X → REr X X')) ∧
  (Lhd z (σ.o r) (ρ.o r) ∧ isOT (σ.o r) = true ∧
    (T2CCase M r L → (cvals N σ r).Pairwise (fun a b => b ≤ a)))

/-- **Residual (seed part, narrowed twice)**. -/
def T2BelowSeedAtD (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ∀ n, 2 ≤ n →
    (∀ m, 1 ≤ m → m < n → ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ → Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ) →
    ∀ σ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ →
    (∀ b j, r + L ≤ j → j < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n).length → isOT (valB σ b j) = true) →
    σ.v r = ρ.v r →
    SeedFactsD M (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) ρ σ r L

theorem t2BelowSeedAtC_of_D {M : Mat} {ρ : Valn} (h : T2BelowSeedAtD M ρ) : T2BelowSeedAtC M ρ := by
  intro r L hlen hr n hn hlow σ hCN hOT hvr
  obtain ⟨⟨hR, hE⟩, h2⟩ := h r L hlen hr n hn hlow σ hCN hOT hvr
  refine ⟨⟨fun U hU => ?_, hE⟩, h2⟩
  by_cases hrw : RwAbove M ρ r
  · exact hR hrw U hU
  · exact rclaimU_vacuous hrw U hU

/-- **The input `hBXU2` of `translation_order_res30`** from the seed part (narrowed twice) and the absorption part. -/
theorem t2Below_of_seedD_abs (hS : T2AtV3 (fun M ρ => T2BelowSeedAtD M ρ))
    (hA : T2AtV3 (fun M ρ => T2BelowAbsAt M ρ)) : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ) :=
  t2Below_of_seedC_abs (fun M ρ rk C hz h2 => t2BelowSeedAtC_of_D (hS M ρ rk C hz h2)) hA

end Ytosk.ABlw

#print axioms Ytosk.ABlw.t2Below_of_seedD_abs
