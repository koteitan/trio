/-
**frame-holds (agents/std-has-inv/frame-holds): `HFrameV3` split by the use of its fields.**

`HFrameV3` (WfExQ2) asks, at every standard matrix `N` with a valuation, the eight fields of `FrameV3` and the two leaf
conditions. The fields fall into three groups (the classification by use is measured in Lean on the two top theorems,
`agents/std-has-inv/frame-holds/draft_deps.lean`):
- `HFrameQN`: `AbsDSX`, `AbsUS`, `TPLoSX` (the frame `t = 1`, `q ≠ r`). Read only by `V3Main.qn_carrierV3`.
- `HFrameLeaf`: `TP1LeafG`. It gives `Inv3V3.tp1`, read only by `V3Main.qn_carrierV3`.
- `HFrameUnused`: `TPLoQ`, `AbsUW0`, `TrigS0`, `TPLoN`, `AbsDN0` (the frame `t = 1`, `q = r`) and `TP1WLeafG`
  (it gives `Inv3V3.tp1w`). No theorem below the two top theorems reads these six fields of `Inv3V3`.
`hFrameV3_iff_parts`: `HFrameV3` is the conjunction of the three groups.

`TP1LeafPfx`: the shape form of the leaf condition (the subscript `s` is a sum-prefix of the limit subscript `k`);
`tp1LeafG_of_pfx`, `hFrameLeaf_of_pfx`: it gives `TP1LeafG` (a term lemma, `fsD_app`).
-/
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

/-- **`HFrameV3` from its three groups.** -/
theorem hFrameV3_of_parts (hQ : HFrameQN) (hL : HFrameLeaf) (hU : HFrameUnused) : HFrameV3 := by
  intro N σ rk hN hS hE hC hR hG
  obtain ⟨h1, h2, h3⟩ := hQ N σ rk hN hS hE hC hR hG
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hU N σ rk hN hS hE hC hR hG
  exact ⟨⟨h1, h2, h3, u1, u2, u3, u4, u5⟩, hL N σ rk hN hS hE hC hR hG, u6⟩

/-- The split loses nothing. -/
theorem hFrameV3_iff_parts : HFrameV3 ↔ HFrameQN ∧ HFrameLeaf ∧ HFrameUnused := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro N σ rk hN hS hE hC hR hG
      obtain ⟨F, _, _⟩ := h N σ rk hN hS hE hC hR hG
      exact ⟨F.adsx, F.aus, F.tplosx⟩
    · intro N σ rk hN hS hE hC hR hG
      exact (h N σ rk hN hS hE hC hR hG).2.1
    · intro N σ rk hN hS hE hC hR hG
      obtain ⟨F, _, hW⟩ := h N σ rk hN hS hE hC hR hG
      exact ⟨F.tploq, F.auw0, F.trigs, F.tplon, F.adn0, hW⟩
  · rintro ⟨hQ, hL, hU⟩
    exact hFrameV3_of_parts hQ hL hU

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

/-- **`HFrameV3`** from the fields of the frame `q ≠ r`, the shape form of the leaf condition and the unused fields. -/
theorem hFrameV3_of_pfx (hQ : HFrameQN) (hL : HFrameLeafPfx) (hU : HFrameUnused) : HFrameV3 :=
  hFrameV3_of_parts hQ (hFrameLeaf_of_pfx hL) hU

#print axioms hFrameV3_of_parts
#print axioms hFrameV3_iff_parts
#print axioms tp1LeafG_of_pfx
#print axioms hFrameV3_of_pfx

end Ytosk.AFr
