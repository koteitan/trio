/- Shape lemmas for the remaining qn seed leaves.
The former equivalences for the carried frame bundle have been removed. -/
import Ytosk.WfExQ2

namespace Ytosk.AFr
open T Ytosk Ytosk.WfExQ1 Ytosk.WfExQ2

/-- **The fields of the frame `t = 1`, `q ≠ r`**, at every standard matrix. -/
def HFrameQN : Prop :=
  ∀ N σ rk, Std N → N ≠ SRO → N ≠ [] → Cons N σ → Rk N rk → Good3 N σ →
    WfQnE2.AbsDSX N σ rk ∧ AbsUS N σ rk ∧ WfQnE2.TPLoSX N σ rk

/-- **The leaf condition of `TP1C`**, at every standard matrix. -/
def HFrameLeaf : Prop :=
  ∀ N σ rk, Std N → N ≠ SRO → N ≠ [] → Cons N σ → Rk N rk → Good3 N σ → TP1LeafG N σ

/-- **The fields that no live theorem reads**: the frame `t = 1`, `q = r`, and the leaf condition of `TP1WC`. -/
def HFrameUnused : Prop :=
  ∀ N σ rk, Std N → N ≠ SRO → N ≠ [] → Cons N σ → Rk N rk → Good3 N σ →
    TPLoQ N σ rk ∧ AbsUW0 N σ rk ∧ TrigS0 N σ rk ∧ TPLoN N σ ∧ AbsDN0 N σ rk ∧ TP1WLeafG N σ

/-! ## The leaf condition from the shape of the leaf -/

/-- **The shape form of `TP1LeafG`**: at a limit leaf `Ω_k` of a cut whose state side is `Ω_s` (`s` the subscript of
the child), `s` is a sum-prefix of `k`. -/
def TP1LeafPfx (N : Mat) (σ : Valn) : Prop :=
  ∀ i, i < N.length → ∀ (L : List Nat) (c : Nat) (R : List Nat), CL N i = L ++ c :: R → ∀ s y,
    σ.o c = psi s y z → stB σ i L ≠ z →
    lt (stB σ i L) y = true → lt (psi (σ.v i) z z) (psi s y z) = true →
    (split y (psi (succ s) z z)).2 = z → OHole y →
    ∀ k, CPairG s (stB σ i L) y s k → isSucc k = false → OHole k → s < k → ∃ t, k = app s t

/-- A proper sum-prefix stays below the fundamental sequence: `s < fsD (s + t) η` for `t` with a hole, `η ≠ 0`. -/
theorem lt_fsD_app {s t η : T} (ht : t ≠ z) (hO : OHole (app s t)) (hη : η ≠ z) : s < fsD (app s t) η := by
  rw [fsD_app s ht η]
  exact lt_app_of (fsD_ne_z_oh (ohole_app_inv0 ht hO) hη)

/-- **`TP1LeafG` from the shape form.** -/
theorem tp1LeafG_of_pfx {N : Mat} {σ : Valn} (h : TP1LeafPfx N σ) : TP1LeafG N σ := by
  intro i hi L c R hcl s y hcy hB hlt htr hlo hOy k hp hk hOk hsk
  obtain ⟨t, rfl⟩ := h i hi L c R hcl s y hcy hB hlt htr hlo hOy k hp hk hOk hsk
  have ht : t ≠ z := by
    rintro rfl
    rw [app_z_right] at hsk
    exact lt_irrefl' _ hsk
  exact lt_fsD_app ht hOk (by simp [one])

/-- **The shape form at every standard matrix.** -/
def HFrameLeafPfx : Prop :=
  ∀ N σ rk, Std N → N ≠ SRO → N ≠ [] → Cons N σ → Rk N rk → Good3 N σ → TP1LeafPfx N σ

theorem hFrameLeaf_of_pfx (h : HFrameLeafPfx) : HFrameLeaf :=
  fun N σ rk hN hS hE hC hR hG => tp1LeafG_of_pfx (h N σ rk hN hS hE hC hR hG)

#print axioms tp1LeafG_of_pfx

end Ytosk.AFr
