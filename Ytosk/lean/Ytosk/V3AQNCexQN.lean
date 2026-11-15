/-
**`T2VRAQNDom` and `T2SeedQNDomF` fail at standard matrices in the configuration qn (agent QN, 2026-11-15).**

`CexV.M` (26 columns) and `CexF.M` (25 columns) are standard (reached from SRO by expansions), their last column has
row 2 = 1, `r = P_2(x)`, `q = P_0(x) ≠ r`, `CL M r = Lc ++ [q]` with `Lc ≠ []`, and `σ` satisfies the evaluation equations.
- `CexV.not_t2VRAQNDom`: at the path level `0` of `r` the component `B + Ω_ω` of `s′` escapes the three bounds.
- `CexF.not_t2SeedQNDomF`: at the cut `0` (below every level of `r`) a component of `s′` escapes the five bounds.
The step context `StepCtx3` of the residuals is not proved for these matrices here; that the residuals of
`translation_order_res30` cannot all hold is `Ytosk.AQN.Cex.res30_hyps_false` (`V3AQNCex.lean`).
-/
import Ytosk.V3AQNPath
import Ytosk.ExpGexp

namespace Ytosk.AQN
open T V3Main V3Main.SeedPF
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

private theorem std_fold : ∀ (ns : List Nat) (K : Mat), Std K → Std (ns.foldl expand K)
  | [], _, h => h
  | n :: ns, K, h => std_fold ns (expand K n) (Std.exp n h)

namespace CexV

def M : Mat := [(0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (1, 1, 0), (2, 2, 1), (3, 2, 1), (4, 1, 0), (5, 2, 1), (6, 2, 0), (7, 3, 0), (2, 2, 1), (3, 2, 1), (4, 0, 0), (5, 1, 1), (6, 1, 1), (7, 1, 0), (5, 1, 0), (6, 2, 1), (7, 2, 1), (8, 1, 0), (9, 2, 1), (10, 2, 0), (11, 3, 0), (6, 2, 1), (3, 2, 1)]
def trace : List Nat := [2, 1, 1, 2, 2, 2, 3, 2, 2, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 2, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 0, 2, 0, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 0, 0, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 0, 1, 1, 1, 2, 0, 1, 2, 2, 1, 0, 0, 1, 1, 2, 1, 0, 0, 1, 1, 2, 0, 1, 1, 1, 2, 2, 1, 0, 0, 1, 1, 2, 1, 0, 0, 1, 1, 2, 0, 1, 1, 1, 2, 1, 0, 0, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 0]
def σO : List T := [(psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z (psi z z z))) z) z z)) z), (psi (psi (psi z z z) z z) z z), (psi (psi z (psi z z z) z) (psi (psi z z z) z z) z), (psi (psi z z z) z z), (psi (psi z z z) (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z (psi z z z))) z) z z)) z), (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z z), (psi (psi z (psi z z z) z) (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z), (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) (psi z z z)) z z), (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z (psi z z z))) z) z z), (psi (psi z (psi z z z) z) (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z) z), (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z), (psi (psi (psi z z z) z z) z z), (psi (psi z (psi z z z) z) (psi (psi z z z) z z) z), (psi (psi z z z) z z), (psi (psi z z z) (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z), (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z z), (psi (psi z (psi z z z) z) (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z), (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) (psi z z z)) z z), (psi (psi z (psi z z z) z) z z), (psi (psi z (psi z z z) z) z z)]
def σV : List T := [z, (psi (psi z z z) z z), (psi z (psi z z z) z), (psi z z z), (psi z z z), (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi z (psi z z z) z), (psi z z z), (psi z (psi z z z) z), (psi z (psi z z z) z), (psi z (psi z z z) (psi z z z)), (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z (psi z z z))) z), (psi z (psi z z z) z), z, (psi (psi z z z) z z), (psi z (psi z z z) z), (psi z z z), (psi z z z), (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi z (psi z z z) z), (psi z z z), (psi z (psi z z z) z), (psi z (psi z z z) z), (psi z (psi z z z) (psi z z z)), (psi z (psi z z z) z), (psi z (psi z z z) z)]

/-- `M` is standard: reached from SRO by the expansions of `trace`. -/
theorem standard : Std M := by
  have h : trace.foldl expand SRO = M := by decide
  rw [← h]
  exact std_fold trace SRO Std.sro

def σ : Valn := ⟨fun i => σO.getD i z, fun i => σV.getD i z⟩

theorem cons : Cons M σ := by unfold Cons; decide

/-- The configuration qn: `x = 25` is the last column, `r = 4`, `q = 11`, `Lc = [5]`. -/
theorem config : 4 + 21 + 1 = M.length ∧ par M 2 (4 + 21) = some 4 ∧ par M 0 (4 + 21) = some 11 ∧
    CL M 4 = [5] ++ [11] := by decide

/-- The component of `s′` at the level `0` that escapes the bounds. -/
def G : T := (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z))

/-- **`T2VRAQNDom` fails at the standard matrix `M`** (at the path level `0` of `r`). -/
theorem not_t2VRAQNDom : ¬ T2VRAQNDom M σ 4 21 11 [5] := by
  intro h
  have hp : PathLvAll M σ 4 z :=
    PathLvAll.top (M := M) (ρ := σ) (k := 0) (c := 4) (Lc := [1]) (R := []) (s := (psi z z z)) (y := (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z (psi z z z))) z) z z)))
      (by decide) (by decide) (by decide)
  exact absurd (h z (Or.inr hp) (by decide) G (by decide)) (by decide)

end CexV

namespace CexF

def M : Mat := [(0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (1, 1, 1), (2, 1, 0), (3, 2, 1), (4, 2, 1), (5, 1, 0), (6, 2, 1), (7, 1, 0), (8, 2, 1), (5, 0, 0), (3, 2, 1), (4, 2, 1), (5, 0, 0), (6, 1, 1), (7, 1, 1), (8, 1, 0), (6, 1, 1), (7, 1, 1), (4, 2, 1)]
def trace : List Nat := [3, 1, 2, 1, 1, 1, 1, 2, 2, 1, 3, 1, 2, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 2, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 0, 2, 0, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 1, 0, 0, 2, 0, 1, 2, 0, 1, 2, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0, 1, 2, 0, 1, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 0]
def σO : List T := [(psi z (psi (psi (psi (psi z (psi z z z) z) z z) z z) z (psi (psi z (psi z z z) z) (psi (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) z z) z) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) z z) z) (psi z z z)) z)) z) z (psi (psi z (psi (psi (psi z (psi z z (psi z z z)) z) z z) z (psi z z z)) z) z z)) z)) z), (psi (psi (psi (psi z (psi z z z) z) z z) z z) z z), (psi (psi z (psi z z z) z) (psi (psi (psi z (psi z z z) z) z z) z z) z), (psi (psi (psi z (psi z z z) z) z z) z z), (psi (psi (psi z (psi z z z) z) z z) z z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) z) z z) z), (psi (psi z (psi z z z) z) z z), (psi (psi z (psi z z z) z) (psi (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) z z) z) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) z z) z) (psi z z z)) z)) z) z (psi (psi z (psi (psi (psi z (psi z z (psi z z z)) z) z z) z (psi z z z)) z) z z)) z), (psi (psi z (psi z z z) z) (psi (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) z z) z) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) z z) z) (psi z z z)) z)) z) z (psi (psi z (psi (psi (psi z (psi z z (psi z z z)) z) z z) z (psi z z z)) z) z z)) z), (psi (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) z z) z) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) z z) z) (psi z z z)) z)) z) z z), (psi (psi z (psi z z z) (psi z (psi z z z) z)) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) z z) z) z) (psi z z z)) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) z z) z) z) z), (psi (psi z (psi z z z) (psi z (psi z z z) z)) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) z z) z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) z z) z), (psi (psi z (psi z z z) (psi z (psi z z z) z)) z z), (psi z z z), (psi (psi z (psi (psi (psi z (psi z z (psi z z z)) z) z z) z (psi z z z)) z) z z), (psi (psi z (psi z z z) (psi z (psi z z z) z)) (psi z (psi (psi (psi z (psi z z (psi z z z)) z) z z) z z) z) z), (psi z (psi (psi (psi z (psi z z (psi z z z)) z) z z) z z) z), (psi (psi (psi z (psi z z (psi z z z)) z) z z) z z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z (psi z z z)) z) z z) z), (psi (psi z (psi z z (psi z z z)) z) z z), (psi (psi z (psi z z (psi z z z)) z) z z), (psi (psi z (psi z z z) z) z z), (psi (psi z (psi z z z) (psi z (psi z z z) z)) z z)]
def σV : List T := [z, (psi (psi (psi z (psi z z z) z) z z) z z), (psi z (psi z z z) z), (psi (psi z (psi z z z) z) z z), (psi (psi z (psi z z z) z) z z), (psi z (psi z z z) z), (psi z (psi z z z) z), (psi z (psi z z z) z), (psi z (psi z z z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) z z) z) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z (psi z z z) z)) z z) z) (psi z z z)) z)) z), (psi z (psi z z z) (psi z (psi z z z) z)), (psi z (psi z z z) z), (psi z (psi z z z) (psi z (psi z z z) z)), (psi z (psi z z z) z), (psi z (psi z z z) (psi z (psi z z z) z)), z, (psi z (psi (psi (psi z (psi z z (psi z z z)) z) z z) z (psi z z z)) z), (psi z (psi z z z) (psi z (psi z z z) z)), z, (psi (psi z (psi z z (psi z z z)) z) z z), (psi z (psi z z z) z), (psi z (psi z z (psi z z z)) z), (psi z (psi z z (psi z z z)) z), (psi z (psi z z z) z), (psi z (psi z z z) (psi z (psi z z z) z))]

/-- `M` is standard: reached from SRO by the expansions of `trace`. -/
theorem standard : Std M := by
  have h : trace.foldl expand SRO = M := by decide
  rw [← h]
  exact std_fold trace SRO Std.sro

def σ : Valn := ⟨fun i => σO.getD i z, fun i => σV.getD i z⟩

theorem cons : Cons M σ := by unfold Cons; decide

/-- The configuration qn: `x = 24` is the last column, `r = 8`, `q = 16`, `Lc = [9]`. -/
theorem config : 8 + 16 + 1 = M.length ∧ par M 2 (8 + 16) = some 8 ∧ par M 0 (8 + 16) = some 16 ∧
    CL M 8 = [9] ++ [16] := by decide

/-- The component of `s′` at the cut `0` that escapes the bounds. -/
def G : T := (psi (psi (psi z (psi z z (psi z z z)) z) z z) z z)

/-- **`T2SeedQNDomF` fails at the standard matrix `M`** (at the cut `0`). -/
theorem not_t2SeedQNDomF : ¬ T2SeedQNDomF M σ 8 16 16 [9] := by
  intro h
  exact absurd (h (by decide) z (by decide) G (by decide)) (by decide)

end CexF

#print axioms CexV.standard
#print axioms CexV.cons
#print axioms CexV.not_t2VRAQNDom
#print axioms CexF.standard
#print axioms CexF.cons
#print axioms CexF.not_t2SeedQNDomF

end Ytosk.AQN
