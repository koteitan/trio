/-
**Counterexample to the old strong field `VSmallRAllStrong` (agent QN, 2026-11-15).**

The field was weakened on 2026-11-16. This file records the failure of its old strong form;
it is not a counterexample to the current `Inv3V3`.

`N` (33 columns) is reached from SRO by 152 expansions (`standard`). Its valuation `σ` (`cons`) violates
`VSmallRAllStrong` at the frame `(4, 11)`, at path level `0` of column `4`. The component `G = B + Ω_ω`
of the subscript `Sc` is neither below `Ω_{Sc}` nor below the preceding state `B`; the only component of
`v(4) = 1` at level `0` is `0` (`not_vsmallRAll`). The definitions below retain the matrix and valuation.
-/
import Ytosk.V3InvRes
import Ytosk.ExpGexp

namespace Ytosk.AQN.Cex
open T
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- The strong field used before the repair of 2026-11-16. -/
def VSmallRAllStrong (M : Mat) (ρ : Valn) : Prop :=
  ∀ k c (Lc R : List Nat) s y, CL M k = Lc ++ c :: R → ρ.o c = psi s y z →
    (lt (spArg (ρ.v k) z (sumN (Lc.map ρ.o))) y = true ∧ lt (psi (ρ.v k) z z) (psi s y z) = true) →
    (split y (psi (succ s) z z)).1 ≠ z →
    ∀ u, (u = ρ.v k ∨ PathLvAll M ρ k u) → ¬ lt (ρ.v k) u = true → ∀ g ∈ comps u s,
      g ≤ psi s z z ∨ g ≤ spArg (ρ.v k) z (sumN (Lc.map ρ.o)) ∨ ∃ d ∈ comps u (ρ.v k), g ≤ d

def N : Mat := [(0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (1, 1, 0), (2, 2, 1), (3, 2, 1), (4, 1, 0), (5, 2, 1), (6, 2, 0), (7, 3, 0), (2, 2, 1), (3, 2, 1), (4, 0, 0), (5, 1, 1), (6, 1, 1), (7, 1, 0), (5, 1, 0), (6, 2, 1), (7, 2, 1), (8, 1, 0), (9, 2, 1), (10, 2, 0), (11, 3, 0), (6, 2, 1), (3, 2, 0), (4, 3, 1), (5, 3, 1), (6, 1, 0), (7, 2, 1), (8, 2, 0), (9, 3, 0), (4, 3, 1)]
def trace : List Nat := [2, 1, 1, 2, 2, 2, 3, 2, 2, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 2, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 0, 2, 0, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 0, 0, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 0, 1, 1, 1, 2, 0, 1, 2, 2, 1, 0, 0, 1, 1, 2, 1, 0, 0, 1, 1, 2, 0, 1, 1, 1, 2, 2, 1, 0, 0, 1, 1, 2, 1, 0, 0, 1, 1, 2, 0, 1, 1, 1, 2, 1, 0, 0, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 0, 2, 0, 0, 1]
def σO : List T := [(psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)) z z)) z), (psi (psi (psi z z z) z z) z z), (psi (psi z (psi z z z) z) (psi (psi z z z) z z) z), (psi (psi z z z) z z), (psi (psi z z z) (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)) z z)) z), (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z z), (psi (psi z (psi z z z) z) (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z), (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) (psi z z z)) z z), (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z) (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)) z z)) z), (psi (psi z (psi z z z) z) (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z) z), (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z), (psi (psi (psi z z z) z z) z z), (psi (psi z (psi z z z) z) (psi (psi z z z) z z) z), (psi (psi z z z) z z), (psi (psi z z z) (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z), (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z z), (psi (psi z (psi z z z) z) (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z), (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) (psi z z z)) z z), (psi (psi z (psi z z z) z) z z), (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z) (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)) z z)) z), (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z z), (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)) (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z), (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) (psi z z z)) z z), (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)) z z)]
def σV : List T := [z, (psi (psi z z z) z z), (psi z (psi z z z) z), (psi z z z), (psi z z z), (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi z (psi z z z) z), (psi z z z), (psi z (psi z z z) z), (psi z (psi z z z) z), (psi z (psi z z z) (psi z z z)), (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z), (psi z (psi z z z) z), z, (psi (psi z z z) z z), (psi z (psi z z z) z), (psi z z z), (psi z z z), (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi z (psi z z z) z), (psi z z z), (psi z (psi z z z) z), (psi z (psi z z z) z), (psi z (psi z z z) (psi z z z)), (psi z (psi z z z) z), (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z), (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)), (psi z z z), (psi z (psi z z z) z), (psi z (psi z z z) z), (psi z (psi z z z) (psi z z z)), (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z))]
/-- The argument of `o(4)`. -/
def Yk : T := (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)) z z))
/-- The subscript of `o(11)`. -/
def Sc : T := (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z)
/-- The argument of `o(11)`. -/
def Yc : T := (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)) z z))
/-- The component of `Sc` at the level `0` that violates the bound. -/
def G : T := (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z))

private theorem std_fold : ∀ (ns : List Nat) (K : Mat), Std K → Std (ns.foldl expand K)
  | [], _, h => h
  | n :: ns, K, h => std_fold ns (expand K n) (Std.exp n h)

/-- `N` is standard: reached from SRO by the expansions of `trace`. -/
theorem standard : Std N := by
  have h : trace.foldl expand SRO = N := by decide
  rw [← h]
  exact std_fold trace SRO Std.sro

def σ : Valn := ⟨fun i => σO.getD i z, fun i => σV.getD i z⟩

theorem cons : Cons N σ := by unfold Cons; decide

theorem ne_sro : N ≠ SRO := by decide

theorem ne_nil : N ≠ [] := by decide

/-- **Any valuation that agrees with `σ` on the columns `0, 1, 4, 5, 11` violates `VSmallRAllStrong N`.** -/
theorem not_vsmallRAll_of_agree {ρ : Valn} (e0 : ρ.v 0 = z) (e1 : ρ.o 1 = σ.o 1) (e4o : ρ.o 4 = psi one Yk z)
    (e4v : ρ.v 4 = one) (e5 : ρ.o 5 = σ.o 5) (e11 : ρ.o 11 = psi Sc Yc z) : ¬ VSmallRAllStrong N ρ := by
  intro h
  have hcl0 : CL N 0 = [1] ++ 4 :: [] := by decide
  have hcl4 : CL N 4 = [5] ++ 11 :: [] := by decide
  have hp : PathLvAll N ρ 4 z := by
    have hp0 := PathLvAll.top (M := N) (ρ := ρ) (k := 0) (c := 4) (Lc := [1]) (R := []) (s := one) (y := Yk)
      hcl0 e4o (by rw [e0]; simp only [List.map, e1]; decide)
    rwa [e0] at hp0
  have hG := h 4 11 [5] [] Sc Yc hcl4 e11 (by rw [e4v]; simp only [List.map, e5]; decide) (by decide) z
    (Or.inr hp) (by rw [e4v]; decide) G (by decide)
  rw [e4v] at hG
  simp only [List.map, e5] at hG
  exact absurd hG (by decide)

/-- **`VSmallRAllStrong` fails at the standard matrix `N`.** -/
theorem not_vsmallRAll : ¬ VSmallRAllStrong N σ :=
  not_vsmallRAll_of_agree (by decide) rfl (by decide) (by decide) rfl (by decide)

end Ytosk.AQN.Cex

#print axioms Ytosk.AQN.Cex.standard
#print axioms Ytosk.AQN.Cex.cons
#print axioms Ytosk.AQN.Cex.not_vsmallRAll
