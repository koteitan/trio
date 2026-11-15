/-
Check for `refactor.md`, step 2: the definitions of the restated `HFrameV3` typecheck with the imports of
`WfExQ2.lean` only (so they can be placed in that file), and the slim invariant is built without frame fields.
Nothing here is used by a theorem.
-/
import Ytosk.WfExQ2

namespace Ytosk.AFrDraft
open T Ytosk Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfQnE2

/-- `Inv3V3` without the ten frame fields. -/
structure Inv3V3' (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop where
  cons : Cons M ρ
  good : Good3 M ρ
  rank : Rk M rk
  vs : VSmallF M ρ
  fc : FrameClosed M ρ
  fo : FrameOT M ρ
  kd : BumpKidsDec M ρ
  td : BumpTermDec M ρ
  ph : PH3cG M ρ
  fc3 : FC3 M ρ
  vra : VSmallRAll M ρ
  rootS : ∀ i ∈ roots M, Single (ρ.o i)
  rootP : ((roots M).map ρ.o).Pairwise (fun a b => b ≤ a)

/-- `inv3V3_of_parts` without `FrameV3` and the leaf conditions. -/
theorem inv3V3_of_parts' {N : Mat} {σ : Valn} {rk : Bool → Nat → Nat}
    (hC : Cons N σ) (hG : Good3 N σ) (hR : Rk N rk) (hS : ∀ i ∈ roots N, Single (σ.o i)) (hP : RootP N σ)
    (K : CarryV3 N σ) : Inv3V3' N σ rk :=
  ⟨hC, hG, hR, K.vs, K.fc, K.fo, K.kd, K.td, K.ph, K.fc3, K.vra, hS, hP⟩

/-- The limit leaves of a cut at the seed, on the frames of `D` (as in `V3AFrTP1L.lean`). -/
def TP1LeafS (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop :=
  ∀ r μ b, par M 1 (M.length - 1) = some r → par M 0 (M.length - 1) ≠ some r →
    entry M 2 (M.length - 1) = 0 → ρ.o r = psi μ b z →
    ∀ i (L : List Nat) (c : Nat) (R : List Nat), i < M.length - 1 → DepX M (M.length - 1) true i →
      CL M i = L ++ c :: R → DepX M (M.length - 1) true c → ∀ s y, ρ.o c = psi s y z → stB ρ i L ≠ z →
      lt (stB ρ i L) y = true → lt (psi (ρ.v i) z z) (psi s y z) = true →
      (split y (psi (succ s) z z)).2 = z → OHole y →
      ∀ k, CPairG s (stB ρ i L) y s k → isSucc k = false → OHole k → s < k →
        s < fsD k ((drop1 M (M.length - 1) rk).o r)

def QNFrameInputsL (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop :=
  TP1LeafS M ρ rk ∧ TPLoSX M ρ rk ∧ AbsDSX M ρ rk ∧ AbsUS M ρ rk

/-- The restated `HFrameV3`: the frame facts of the step `t = 1`, `q ≠ r`, at a standard matrix that carries the
slim invariant together with its prefixes. -/
def HFrameV3' : Prop :=
  ∀ M ρ rk, Std M → M ≠ SRO → M ≠ [] → Inv3V3' M ρ rk →
    (∀ j, 1 ≤ j → j < M.length → Inv3V3' (M.take j) (drop1 M j rk) rk) → QNFrameInputsL M ρ rk

end Ytosk.AFrDraft
