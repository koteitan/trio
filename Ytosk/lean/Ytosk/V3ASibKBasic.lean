/-
**The sibling comparison from statements about `Cons`, `Good3`, `Rk` only (agent Sib, 2026-11-16).**

The instance `X = True` of `V3ASibK`: the invariant is `InvB M ρ rk`, that is `Cons M ρ`, `Good3 M ρ`, `Rk M rk`
and nothing else.  `hSibColV3_of_basic`: `HSibColV3` from

- `HDropK XB`: the drop relation `DropV3 M ρ rk` at every standard `M` whose valuation is in standard form;
- `HPreK XB`: `Good3` passes to the proper prefixes, with the canonical drop valuations;
- `HCopy2K XB`: the boundary facts of the copies at a step of type `t = 2` (`T2CopyResE M`);
- `ExpOutV3S XB t` (`t = 0, 1, 2`): every expansion `M[n]` (`n ≥ 2`) of a standard `M` in standard form has a
  valuation in standard form with a smaller root (the sibling comparison of `M` and of its proper prefixes may be
  used);
- `StepMonoV3S XB`: step monotonicity, `v_N(i) ≤ v_M(i)` for `i < x`.

The base `SRO[n]` is proved (`hBaseK_basic`).  None of the hypotheses mentions the fields `VSmallRAll`,
`FrameClosed` of `Inv3V3`, which fail at a standard matrix (`AQN.Cex`).
-/
import Ytosk.V3ASibK

namespace Ytosk.ASib.K
open T Classical WfExQ1 WfExQ2
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false

/-- The empty extra part of the invariant. -/
def XB : Mat → Valn → (Bool → Nat → Nat) → Prop := fun _ _ _ => True

/-- **The basic invariant**: `Cons`, `Good3`, `Rk`. -/
abbrev InvB (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop := InvK XB M ρ rk

theorem invB_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk) :
    InvB M ρ rk := ⟨hC, hG, hR, trivial⟩

/-- **The base `SRO[n]` has the basic invariant.** -/
theorem hBaseK_basic : HBaseK XB := by
  intro n _ _
  obtain ⟨ρ, rk, I, _⟩ := hBaseR n
  exact ⟨ρ, rk, invB_of I.cons I.good I.rank⟩

/-- **`Cons ∧ Good3 ∧ Rk ∧ SibColW` at every standard matrix**, from statements about `Cons`, `Good3`, `Rk`. -/
theorem invB_sib_of_basic (hD : HDropK XB) (hF : HPreK XB) (hCR2 : HCopy2K XB)
    (h0 : ExpOutV3S XB 0) (h1 : ExpOutV3S XB 1) (h2 : ExpOutV3S XB 2) (hMono : StepMonoV3S XB) :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, InvB M ρ rk ∧ SibColW M ρ :=
  inv3V3_sib_of_engines hD hF hBaseK_basic hCR2 h0 h1 h2 hMono

/-- **`HSibColV3`** from statements about `Cons`, `Good3`, `Rk`. -/
theorem hSibColV3_of_basic (hD : HDropK XB) (hF : HPreK XB) (hCR2 : HCopy2K XB)
    (h0 : ExpOutV3S XB 0) (h1 : ExpOutV3S XB 1) (h2 : ExpOutV3S XB 2) (hMono : StepMonoV3S XB) :
    HSibColV3 :=
  hSibColV3_of_engines hD hF hBaseK_basic hCR2 h0 h1 h2 hMono

#print axioms hBaseK_basic
#print axioms invB_sib_of_basic
#print axioms hSibColV3_of_basic

end Ytosk.ASib.K
