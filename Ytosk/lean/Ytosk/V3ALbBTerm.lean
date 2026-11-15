/-
**lb-t2-bump: the subscript sequence of the `q ≠ r` seed against `fsD` (term lemmas). 2026-11-15.**

Class bump of `HCntRoot2` (`x` is the bump child of `q = P_0(x)`, i.e. `q ≠ r`). The value of the seed `r` in
`A[n]` is `ψ_V(B + Ω_{t_{n−1}})` with `t_{j+1} = f(t_j)`, `f = shf V s′`, `s′ = V + ω^S` (`seed_r_value_qnV3`),
and in `A` it is `ψ_V(B + Ω_s)` with `s = V + ω^{S+1}`. Here:

- `step_le_shf`  : `V + ω^S·(j+1) ≤ f(V + ω^S·j)`.
- `tqN_gt`       : `V < t_0` gives `V + ω^S·j < t_j` for every `j` (`f` is strictly monotone above `V`).
- `fsD_add_omega_succ_le` : `fsD(V + ω^{S+1}, k) ≤ V + ω^S·k` (the sum may absorb a tail of `V`).
- `fsD_lt_tqN`   : `fsD(V + ω^{S+1}, k) < t_{k+1}`.

Brute force before Lean: agents/eval-surjective/fsd-lower-bound/lb-t2/lb-t2-bump/test_tq.py.
-/
import Ytosk.V3LBT0B

namespace Ytosk.ALbB
open T Ytosk Ytosk.LB

/-- `m + m·j = m·(j+1)`. -/
theorem add_mulT_left (s Y : T) (j : Nat) :
    add (psi s Y z) (mulT (psi s Y z) j) = mulT (psi s Y z) (j + 1) := by
  cases j with
  | zero => simp [mulT]
  | succ j =>
    rw [mulT_succ_psi s Y (j + 1), mulT_succ_psi s Y j, add_psi_psi, if_neg (lt_irrefl _), add_z_left]

/-- `V ≤ V + X`. -/
theorem le_add_right_self (V X : T) : V ≤ add V X := by
  have := add_le_add_left V (z_le X)
  rwa [add_z_right] at this

/-- **One step of the sequence**: `V + m·(j+1) ≤ f(V + m·j)` for `f = shf V (V + m)`, `m` a single term. -/
theorem step_le_shf {V s b : T} (hV : isOT V = true) (hW : isOT (psi s b z) = true) (j : Nat) :
    add V (mulT (psi s b z) (j + 1)) ≤
      shf V (add V (psi s b z)) (add V (mulT (psi s b z) j)) := by
  have hs' : isOT (add V (psi s b z)) = true := isOT_add hV hW
  have hVs' : V < add V (psi s b z) := lt_add_principal s b V
  have hX : isOT (mulT (psi s b z) j) = true := isOT_mulT hW ⟨s, b, rfl⟩ j
  rw [shf_add hV hs' hVs' hV hX (le_refl V), shf_self, ← add_mulT_left, ← add_assoc']
  exact add_le_add_left _ (le_sh hV hs' (le_of_lt hVs') hX)

/-- **The sequence `t_j` stays above `V + m·j`** when `V < t_0`. -/
theorem tqN_gt {V s b t1 : T} (hV : isOT V = true) (hW : isOT (psi s b z) = true)
    (ht1 : isOT t1 = true) (hVt : V < t1) :
    ∀ j, isOT (tqN V (add V (psi s b z)) t1 j) = true ∧
      add V (mulT (psi s b z) j) < tqN V (add V (psi s b z)) t1 j
  | 0 => ⟨ht1, by simpa [mulT, tqN] using hVt⟩
  | j + 1 => by
    obtain ⟨hot, hlt⟩ := tqN_gt hV hW ht1 hVt j
    have hs' : isOT (add V (psi s b z)) = true := isOT_add hV hW
    have hVs' : V < add V (psi s b z) := lt_add_principal s b V
    have hX : isOT (mulT (psi s b z) j) = true := isOT_mulT hW ⟨s, b, rfl⟩ j
    refine ⟨isOT_shf hV hs' hVs' hot, lt_of_le_of_lt (step_le_shf hV hW j) ?_⟩
    exact shf_lt_shf hV hs' (le_of_lt hVs') (isOT_add hV hX) hot (le_add_right_self V _) hlt

/-- The prefix `P` of `V` kept by `V + W` is also kept by `V + X` when the head of `X` is below `W`. -/
theorem app_prefix_le {s y X : T} (hXot : isOT X = true)
    (hX : ∀ d e f, X = psi d e f → psi d e z < psi s y z) :
    ∀ V : T, ∃ P, add V (psi s y z) = app P (psi s y z) ∧ app P X ≤ add V X
  | z => ⟨z, by simp, by simp⟩
  | psi a b c => by
    by_cases h : psi a b z < psi s y z
    · refine ⟨z, ?_, ?_⟩
      · rw [add_psi_psi, if_pos h]; rfl
      · simpa using le_add_left_self hXot (psi a b c)
    · obtain ⟨P, hP, hle⟩ := app_prefix_le hXot hX c
      refine ⟨psi a b P, ?_, ?_⟩
      · rw [add_psi_psi, if_neg h, hP]; rfl
      · cases hXe : X with
        | z =>
          rw [hXe, add_z_right] at hle
          rw [add_z_right, app_psi]
          exact psi_le_psi_of (Or.inr ⟨rfl, Or.inr ⟨rfl, hle⟩⟩)
        | psi d e f =>
          have hd := hX d e f hXe
          have hnl : ¬ psi a b z < psi d e z := fun h' => h (lt_trans h' hd)
          rw [hXe] at hle
          rw [add_psi_psi, if_neg hnl, app_psi]
          exact psi_le_psi_of (Or.inr ⟨rfl, Or.inr ⟨rfl, hle⟩⟩)

/-- **`fsD(V + ω^{S+1}, k) ≤ V + ω^S·k`.** -/
theorem fsD_add_omega_succ_le {S : T} (hS : isOT S = true) (V : T) (k : Nat) :
    fsD (add V (omega (app S one))) (natT k) ≤ add V (mulT (omega S) k) := by
  obtain ⟨s, b, h1, h2⟩ := omega_succ_form hS
  rw [h1, h2]
  have hWot : isOT (psi s b z) = true := by rw [← h1]; exact isOT_omega hS
  obtain ⟨P, hP, hle⟩ := app_prefix_le (s := s) (y := app b one) (X := mulT (psi s b z) k)
    (isOT_mulT hWot ⟨s, b, rfl⟩ k) (by
      intro d e f hX
      cases k with
      | zero => simp [mulT] at hX
      | succ k =>
        rw [mulT_succ_psi] at hX
        obtain ⟨rfl, rfl, -⟩ := T.psi.inj hX
        exact psi_lt_succ_arg s b) V
  rw [hP, fsD_app P (by simp), WfCofC1.fsD_succArg]
  exact hle

/-- **The subscript of the new value beats `fsD` of the old subscript**: for `s = V + ω^{S+1}`,
`s′ = V + ω^S`, `V < t_0` and `t_{j+1} = shf V s′ (t_j)`: `fsD(s, k) < t_{k+1}`. -/
theorem fsD_lt_tqN {V S t1 : T} (hV : isOT V = true) (hS : isOT S = true) (ht1 : isOT t1 = true)
    (hVt : V < t1) (k : Nat) :
    fsD (add V (omega (app S one))) (natT k) < tqN V (add V (omega S)) t1 (k + 1) := by
  obtain ⟨s, b, h1⟩ := omega_psi_form S
  have hW : isOT (psi s b z) = true := by rw [← h1]; exact isOT_omega hS
  have h := fsD_add_omega_succ_le hS V k
  rw [h1] at h ⊢
  exact lt_of_le_of_lt (le_trans h (add_le_add_left V (mulT_le_succ _ k)))
    (tqN_gt hV hW ht1 hVt (k + 1)).2

/-- The same with `t_k` in place of `t_{k+1}`. -/
theorem fsD_lt_tqN' {V S t1 : T} (hV : isOT V = true) (hS : isOT S = true) (ht1 : isOT t1 = true)
    (hVt : V < t1) (k : Nat) :
    fsD (add V (omega (app S one))) (natT k) < tqN V (add V (omega S)) t1 k := by
  obtain ⟨s, b, h1⟩ := omega_psi_form S
  have hW : isOT (psi s b z) = true := by rw [← h1]; exact isOT_omega hS
  have h := fsD_add_omega_succ_le hS V k
  rw [h1] at h ⊢
  exact lt_of_le_of_lt h (tqN_gt hV hW ht1 hVt k).2

end Ytosk.ALbB

#print axioms Ytosk.ALbB.fsD_lt_tqN
#print axioms Ytosk.ALbB.fsD_lt_tqN'
