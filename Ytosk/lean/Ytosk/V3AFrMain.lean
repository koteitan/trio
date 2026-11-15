/-
**frame-holds (agents/std-has-inv/frame-holds): `HFrameV3` from its residuals.**

`hFrameV3_of_res`: `HFrameV3` from
- `HFrameQN` (the three fields of the frame `t = 1`, `q ≠ r`; `frame-qn`),
- `HFrameLeafPfx` (the shape form of the limit leaves; `frame-leaf`),
- `HFrameUnusedS` (the five fields of the frame `q = r` and the successor part of `TP1WLeafG`; `frame-unused`:
  no theorem below the two top theorems reads the fields of `Inv3V3` that these give).
-/
import Ytosk.V3AFrTP1L

namespace Ytosk.AFr
open T Ytosk Ytosk.WfExQ1 Ytosk.WfExQ2

/-- **The unread fields**, with `TP1WLeafG` reduced to its successor part. -/
def HFrameUnusedS : Prop :=
  ∀ N σ rk, Std N → N ≠ SRO → N ≠ [] → Cons N σ → Rk N rk → Good3 N σ →
    TPLoQ N σ rk ∧ AbsUW0 N σ rk ∧ TrigS0 N σ rk ∧ TPLoN N σ ∧ AbsDN0 N σ rk ∧ TP1WSucc N σ

theorem hFrameUnused_of_S (hU : HFrameUnusedS) (hL : HFrameLeafPfx) : HFrameUnused := by
  intro N σ rk hN hS hE hC hR hG
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hU N σ rk hN hS hE hC hR hG
  exact ⟨u1, u2, u3, u4, u5, tp1WLeafG_of_pfx u6 (hL N σ rk hN hS hE hC hR hG)⟩

/-- **`HFrameV3` from the residuals of `frame-qn`, `frame-leaf`, `frame-unused`.** -/
theorem hFrameV3_of_res (hQ : HFrameQN) (hL : HFrameLeafPfx) (hU : HFrameUnusedS) : HFrameV3 :=
  hFrameV3_of_parts hQ (hFrameLeaf_of_pfx hL) (hFrameUnused_of_S hU hL)

#print axioms hFrameV3_of_res

end Ytosk.AFr
