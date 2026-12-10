/-
**Counterexample to the leaf `C1UntopLinks` (and so to the old leaf `C1UntopPath`), 2026-12-11.**

`N` (18 columns) is standard: it is reached from SRO by the 120 expansions of `trace` (`standard`).
It is a case C1 with an untopped last counted child: `x = 17`, `r = P_2(x) = 0`, `q = P_0(x) = 16`,
`upg(16) = none`, `CL_T(0) = [1, 7]` in `T = N.take 17`, and `c0 = 7` is not topped in `T`
(its children are `8 = bump 7` and `9`).
The row-0 path from `c0` to `q - 1 = 15` is `7, 9, 13, 14, 15`. Its link `9 → 13` is not a bump link
(`col 13 = (3,2,1)`, `bump 9 = (3,1,1)`) and not counted: `13` is the upgrade target of `12`
(`upg T 12 = some 13`) and topped (its only child `14` is `bump 13`). So `C1UntopLinks N` fails
(`not_links`). The measured sets missed it: they contain matrices of at most 14 columns.
-/
import Ytosk.V3C2NoMid

namespace Ytosk.ACpF.LinksCex
open T
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def N : Mat := [(0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (1, 1, 1),
  (2, 1, 1), (2, 1, 0), (3, 2, 1), (4, 2, 1), (5, 2, 0), (3, 2, 1), (4, 2, 1), (5, 1, 0), (1, 1, 1), (2, 1, 1)]

def trace : List Nat := [3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 1, 1, 1, 1, 2, 2, 2, 1, 0, 1, 1, 1, 1,
  1, 1, 1, 1, 2, 2, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 0, 1,
  1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2,
  1, 1, 1, 1, 1, 1, 2, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0]

private theorem std_fold : ∀ (ns : List Nat) (K : Mat), Std K → Std (ns.foldl expand K)
  | [], _, h => h
  | n :: ns, K, h => std_fold ns (expand K n) (Std.exp n h)

/-- `N` is standard: reached from SRO by the expansions of `trace`. -/
theorem standard : Std N := by
  have h : trace.foldl expand SRO = N := by decide
  rw [← h]
  exact std_fold trace SRO Std.sro

theorem ne_sro : N ≠ SRO := by decide

/-- **`C1UntopLinks` fails at the standard matrix `N`**: the link `9 → 13` of the path from `c0 = 7`
to `q - 1 = 15` is neither a bump link nor counted. -/
theorem not_links : ¬ C1UntopLinks N := by
  intro h
  have hncl : ¬ ∃ Lc, CL N 0 = Lc ++ [16] := by
    rintro ⟨Lc, hLc⟩
    have h1 : CL N 0 = [1, 7] := by decide
    rw [h1] at hLc
    have := congrArg List.getLast? hLc
    simp at this
  have hA1 : Anc0 (N.take (0 + 17)) 7 9 := Anc0.step (by decide) (Anc0.refl 7)
  have hA2 : Anc0 (N.take (0 + 17)) 13 (16 - 1) :=
    Anc0.step (b := 14) (by decide) (Anc0.step (by decide) (Anc0.refl 13))
  have hC := h 0 17 (by decide) (by decide) 16 (by decide) (by decide) hncl (by decide) [1] 7 (by decide)
    (by decide) 9 13 hA1 (by decide) hA2 (by decide)
  exact hC.2 ⟨by decide, by decide⟩

/-- The old leaf `C1UntopPath` fails at `N` as well. -/
theorem not_path : ¬ C1UntopPath N := fun h => not_links
  (fun r L hlen hr q hq hqr hncl hun Lc c0 hCL htop => (h r L hlen hr q hq hqr hncl hun Lc c0 hCL htop).2)

end Ytosk.ACpF.LinksCex

#print axioms Ytosk.ACpF.LinksCex.standard
#print axioms Ytosk.ACpF.LinksCex.not_links
#print axioms Ytosk.ACpF.LinksCex.not_path
