/- The qn seed shape lemma on a consistent induction context. -/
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

/-- At a step of the induction the shape form gives the leaves at the seed (the seed is at least `E_μ`). -/
theorem tp1LeafS_of_pfx_ctx {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : V3Main.StepCtx3 M ρ rk)
    (h : TP1LeafPfx M ρ) : TP1LeafS M ρ rk :=
  tp1LeafS_of_pfx h (fun r μ b h1 h0 h2 hro hz => by
    have hE := seedGeE_of_ctx C r μ b h1 h0 h2 hro
    rw [hz] at hE
    exact T.not_lt_z _ (lt_of_lt_of_le (show z < etaE μ from T.z_lt_psi _ _ _) hE))

#print axioms tp1LeafS_of_pfx_ctx

end Ytosk.AFr
