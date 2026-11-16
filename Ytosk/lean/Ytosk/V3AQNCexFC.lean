/-
**Counterexample to the old strong field `FrameClosedStrong` (agent QN, 2026-11-15).**

The field was weakened to use `FrameDomW` on 2026-11-16. This records the old strong field only;
it is not a counterexample to the current `FrameClosed`.

At the frame `(4, 11)` of `N` (the state before column `11` is `B`, `o(11) = ψ_{Sc}(Yc)`, the frame rewrites): for the cut
`u = 0` and `C = B + 1` (`B < C`, `Ω_{Sc} < C`, `C ≤ H Sc Yc`), the component `G = B + Ω_ω` of `Sc` is above `C`, above every
component of `C` and above the component `0` of `v(4) = 1`. So `FrameDom` fails there (`not_frameClosed`).
-/
import Ytosk.V3AQNCex

namespace Ytosk.AQN.Cex
open T
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def FrameClosedStrong (M : Mat) (ρ : Valn) : Prop :=
  ∀ i, i < M.length → ∀ (L : List Nat) (c : Nat) (R : List Nat), CL M i = L ++ c :: R → ∀ s y,
    ρ.o c = psi s y z →
    lt (spArg (ρ.v i) z (sumN (L.map ρ.o))) y = true ∧ lt (psi (ρ.v i) z z) (psi s y z) = true →
    FrameDom (ρ.v i) (spArg (ρ.v i) z (sumN (L.map ρ.o))) s (H s y)

/-- **`FrameClosedStrong` fails at the standard matrix `N`.** -/
theorem not_frameClosed : ¬ FrameClosedStrong N σ := by
  intro h
  have hF := h 4 (by decide) [5] 11 [] (by decide) Sc Yc (by decide) (by decide)
  have hG := hF z (by decide) (app (spArg (σ.v 4) z (sumN ([5].map σ.o))) one) (by decide) (by decide) (by decide)
    G (Or.inr (by decide))
  exact absurd hG (by decide)

#print axioms not_frameClosed

end Ytosk.AQN.Cex
