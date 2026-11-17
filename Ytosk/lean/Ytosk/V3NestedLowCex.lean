/-
Task 14: the proposed pure term route to NestedKeepLow is false.
These examples do not claim to be values of standard matrices.

The remaining matrix-specific obligation, at the copy frame of T2VRAK, is:
  P = G2 M r L (n - 1), V = rhoP.v r, a = rhoP.v i, s = rhoP.v c;
  i is guarded, c is its counted child, and the shifted trigger and high
  part are nonzero. For every t in nestedSubs V fuel (sub s V), prove
    V < lev (sub t V)
  or, when this fails, the prefix conclusion of NestedKeepLow directly.

T2GuardVal bounds the values of unguarded dependency columns by V, but
does not identify the column origin of a member of nestedSubs. gv_gt
only bounds a guarded column's value strictly above V; that inequality
does not imply the displayed head inequality (t = V + 1 is the example).
-/
import Ytosk.V3VDomNested

namespace Ytosk.NestedLowCex

open T

/-- A nonzero base and standard terms do not imply that nested heads move.
Here `V = 1`, `t = 2`, and `s = psi_2(0)`. -/
theorem term_head_counterexample :
    let V := one
    let t := psi z z one
    let s := psi t z z
    isOT V = true ∧ isOT t = true ∧ isOT s = true ∧
      V < s ∧ t ∈ nestedSubs V 1 (sub s V) ∧ ¬ V < lev (sub t V) := by
  decide

/-- Even the prefix conclusion needs more than standardness and `V < a <= s`.
Here `V' = 2`, `a = psi_1(0)`, and `s = psi_2(0)`. -/
theorem term_keep_counterexample :
    let V := one
    let V' := psi z z one
    let a := psi one z z
    let s := psi V' z z
    isOT V = true ∧ isOT V' = true ∧ isOT a = true ∧ isOT s = true ∧
      V < V' ∧ V < a ∧ a ≤ s ∧
      ¬ NestedKeepLow V V' a s := by
  dsimp
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  intro h
  have hbad := h 1 (psi z z one) (by decide) (by decide)
  rcases hbad with ⟨w, hw⟩
  have hleft : VDomP.keep (psi z z one)
      (sh one (psi z z one) (sub (psi one z z) one)) = z := by
    simp [one, sub, sh, lt, VDomP.keep]
    decide
  have hright : VDomP.keep (psi z z one)
      (sh one (psi z z one) (sub (psi z z one) one)) = psi z z one := by
    simp [one, sub, sh, lt, VDomP.keep]
  rw [hleft, hright] at hw
  cases hw

/-- The same example meets the shifted trigger and the nonzero-high-part
premises. Thus those term premises do not repair the pure term claim either.
The example is not asserted to arise from a matrix valuation. -/
theorem term_frame_counterexample :
    let V := one
    let V' := psi z z one
    let a := psi one z z
    let s := psi V' z z
    let y := psi (succ s) z z
    isOT (psi s y z) = true ∧
      isOT (shf V V' a) = true ∧
      V' = app V one ∧
      V < a ∧ V < s ∧ a ≤ s ∧
      lt (sh V V' (spArg a z (sumN []))) (sh V V' y) = true ∧
      lt (psi (shf V V' a) z z) (psi (shf V V' s) (sh V V' y) z) = true ∧
      (split (sh V V' y) (psi (succ (shf V V' s)) z z)).1 ≠ z ∧
      ¬ NestedKeepLow V V' a s := by
  dsimp
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide, ?_, ?_, ?_,
    term_keep_counterexample.2.2.2.2.2.2.2⟩
  all_goals simp [shf, sh, one, sub, lt, add, succ, app, split, spArg]
  all_goals decide

theorem not_vDomNested_term :
    ¬ VDomNested one (psi z z one) (psi one z z) []
      (psi (psi (psi z z one) z z) (psi (succ (psi (psi z z one) z z)) z z) z) z := by
  intro h
  obtain ⟨_, _, _, hVa, hVs, _, htr1, htr2, hhigh, hno⟩ := term_frame_counterexample
  exact hno (h hVa _ _ rfl hVs htr1 htr2 hhigh)
#print axioms term_head_counterexample
#print axioms term_keep_counterexample
#print axioms term_frame_counterexample
#print axioms not_vDomNested_term

end Ytosk.NestedLowCex
