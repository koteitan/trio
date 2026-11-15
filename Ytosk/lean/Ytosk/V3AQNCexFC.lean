/-
**The field `FrameClosed` of `Inv3V3` fails at the standard matrix `Ytosk.AQN.Cex.N` too (agent QN, 2026-11-15).**

At the frame `(4, 11)` of `N` (the state before column `11` is `B`, `o(11) = ψ_{Sc}(Yc)`, the frame rewrites): for the cut
`u = 0` and `C = B + 1` (`B < C`, `Ω_{Sc} < C`, `C ≤ H Sc Yc`), the component `G = B + Ω_ω` of `Sc` is above `C`, above every
component of `C` and above the component `0` of `v(4) = 1`. So `FrameDom` fails there (`not_frameClosed`).
-/
import Ytosk.V3AQNCex

namespace Ytosk.AQN.Cex
open T
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- **`FrameClosed` fails at the standard matrix `N`.** -/
theorem not_frameClosed : ¬ FrameClosed N σ := by
  intro h
  have hF := h 4 (by decide) [5] 11 [] (by decide) Sc Yc (by decide) (by decide)
  have hG := hF z (by decide) (app (spArg (σ.v 4) z (sumN ([5].map σ.o))) one) (by decide) (by decide) (by decide)
    G (Or.inr (by decide))
  exact absurd hG (by decide)

#print axioms not_frameClosed

end Ytosk.AQN.Cex
