/-
**The base case of the sibling comparison (agent Sib, 2026-11-15).**

`SRO[n] = (0,0,0) ((1,1,1)(2,1,1)(3,1,0))^n` (`Mlen (1 + 3n)`).  Only the root has more than one child; its
children are the columns `(1,1,1)`.  For two adjacent ones `u < w`, the column `w − 1 = (3,1,0)` upgrades to `w`
and `u` is topped: the inflation case.  So `SibBase` holds, and the joint induction needs no base hypothesis.
-/
import Ytosk.V3ASibStep

namespace Ytosk.ASib
open T Classical WfExQ1 WfExQ2
open Ytosk.V3Main Ytosk.V3Main.SeedPF

/-- **The base case holds.** -/
theorem sibBase_holds : SibBase := by
  intro n ρ rk I p u w hu hw huw hnext hcol
  have hN : Std (expand SRO n) := Std.exp n Std.sro
  have hS : expand SRO n ≠ SRO := ne_SRO_of_rk I.rank
  have hX := (sInvXJ_std hN hS).1
  have hC := I.cons
  have hG := I.good
  rw [expand_SRO_eq] at hX hC hG hu hw hnext hcol
  have key : ∀ c, c ∈ children (Mlen (1 + 3 * n)) p →
      (p = 0 ∧ 1 ≤ c ∧ c < 1 + 3 * n ∧ (c - 1) % 3 = 0) ∨ (c = p + 1 ∧ 1 ≤ p) := by
    intro c hc
    obtain ⟨hcL, hp⟩ := mem_children_iff.mp hc
    rw [Mlen_length] at hcL
    have hpc := par_lt _ 0 c p hp
    by_cases hck : (c - 1) % 3 = 0
    · rw [Mlen_par0_A hcL (by omega) hck] at hp
      cases hp
      exact Or.inl ⟨rfl, by omega, hcL, hck⟩
    · rw [Mlen_par0_BD hcL (by omega) hck] at hp
      cases hp
      right
      refine ⟨by omega, ?_⟩
      by_contra h
      have : c = 1 := by omega
      subst this
      exact hck rfl
  rcases key u hu with ⟨hp0, hu1, huL, huk⟩ | ⟨hup1, hp1⟩
  · rcases key w hw with ⟨_, hw1, hwL, hwk⟩ | ⟨_, hp1⟩
    · have hup : upg (Mlen (1 + 3 * n)) (w - 1) = some w := by
        have h := Mlen_upg_D (L := 1 + 3 * n) (i := w - 1) (by omega) (by omega) (by omega)
        rwa [show w - 1 + 1 = w by omega] at h
      have hT : topped (Mlen (1 + 3 * n)) u = true := Mlen_topped_A huL hu1 huk
      obtain ⟨hu1', hu2, hz2, j, hj, hjb, hz⟩ := upg_leaf_under_bump hX hu hw huw hnext hcol hup hT
      exact le_of_lt (v_lt_of_upg_under_bump hC hG hu1' hu2 hj hjb hz hz2 hup)
    · omega
  · rcases key w hw with ⟨h0, _⟩ | ⟨hw1, _⟩
    · omega
    · omega

/-- **`HSibColV3` from the joint induction, step monotonicity and the copy pairs outside the proved cases**
(no base hypothesis). -/
theorem hSibColV3_of_mono_copyU4' (hD : HDropV3) (hF : HFrameV3)
    (h0 : ExpOutV3S 0) (h1 : ExpOutV3S 1) (h2 : ExpOutV3S 2)
    (hMono : StepMonoSibV3) (hCopy : SibCopyU4) : HSibColV3 :=
  hSibColV3_of_mono_copyU4 hD hF h0 h1 h2 sibBase_holds hMono hCopy

#print axioms sibBase_holds
#print axioms hSibColV3_of_mono_copyU4'

end Ytosk.ASib
