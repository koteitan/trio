/-
**t2-below, the seed part: `SeedRelN` from a member of the fundamental sequence (2026-11-16).**

If the argument `X′` of `o_N(r)` is `fs X j` for a natural index `j` in range (`ValidLt X j`), is not `X` without its
last summand, is standard and has high summands, then `SeedRelN ρ σ r` holds (`core_of_fs`).  This is a sufficient
condition only.  Measured (probe_fsarg.py, the 79 small sets, 6000 matrices sampled from each, n = 2, 3): its
hypothesis on `X′` holds in all instances of the cases sv and C1, in 59,336 of 113,882 of qr, in 23,894 of 63,020 of qn,
and in none of C2.
-/
import Ytosk.V3ABlwFs

namespace Ytosk.ABlw
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem seedRelN_of_fs {ρ σ : Valn} {r : Nat} {X X' : T} {j : Nat}
    (hoM : isOT (ρ.o r) = true) (hX : ρ.o r = psi (ρ.v r) X z) (hX' : σ.o r = psi (ρ.v r) X' z)
    (hV : ValidLt X (natT j)) (heq : X' = fs X (natT j)) (hne : X' ≠ init X)
    (hot : isOT X' = true) (hhi : HiAt (ρ.v r) X') : SeedRelN ρ σ r := by
  rw [hX] at hoM
  rw [heq] at hne
  obtain ⟨f1, f5, f6⟩ := core_of_fs (V := ρ.v r) (isOT_arg hoM) hV hne
  rw [← heq] at f1 f5 f6
  exact ⟨X, X', hX, hX', f1, hot, hhi, f5, f6⟩

end Ytosk.ABlw

#print axioms Ytosk.ABlw.seedRelN_of_fs
