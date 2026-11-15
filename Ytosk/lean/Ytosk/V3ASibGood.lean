/-
**The sibling comparison from two statements about standard matrices (agent Sib, 2026-11-16).**

`hSibColV3_of_good_mono : HGood → HVMono → HSibColV3`, where

- `HGood`: every standard matrix `M ≠ SRO` is in standard form: it has a valuation `ρ` with `Cons M ρ`,
  `Good3 M ρ` and a ranking;
- `HVMono`: the values of the columns before the last column `x` do not grow from `M` to `M[n]`, `n ≥ 1`
  (`M[1] = M.take x`): `v_{M[n]}(i) ≤ v_M(i)` for `i < x`, for valuations in standard form.

This is the instance with no extra part of `KW.hSibColV3_of_inv` (`V3ASibKW2`), with its inductive hypotheses
derived from `HGood` by the uniqueness of the valuation (`agree_of_cons`, `good3_congr`): the passage to prefixes
(`hPreK_of_good`, with `rk_take_all`, `cons_of_rk`, `std_take`), the passage to expansions (`expOutK_of_good`, with
`expand_ne_SRO`, `expand_take_prefix`).  `sibColW_of_good_mono`: for every standard `M ≠ SRO` and every valuation
`ρ` of `M`, every pair of adjacent same-column siblings `u < w` has `ρ.v w ≤ ρ.v u`.

Neither hypothesis mentions a field of `Inv3V3` other than `cons`, `good`, `rank`.  Agent QN's counterexample to
`Inv3V3` (`AQN.Cex`) is not a counterexample to either (measured: `qn_check.py`).
-/
import Ytosk.V3ASibKW2

namespace Ytosk.ASib.KW
open T Classical WfExQ1 WfExQ2
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false

/-- **Every standard matrix is in standard form.** -/
def HGood : Prop :=
  ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Cons M ρ ∧ Good3 M ρ ∧ Rk M rk

/-- **The values before the last column do not grow from `M` to `M[n]`**, `n ≥ 1`, for valuations in standard
form. -/
def HVMono : Prop :=
  ∀ M ρ rk, Std M → M ≠ SRO → 2 ≤ M.length → Cons M ρ → Good3 M ρ → Rk M rk →
    ∀ n, 1 ≤ n → ∀ σ rkN, Cons (expand M n) σ → Good3 (expand M n) σ → Rk (expand M n) rkN →
      ∀ i, i < M.length - 1 → σ.v i ≤ ρ.v i

/-- The basic invariant passes to the proper prefixes, with the canonical drop valuations. -/
theorem hPreK_of_good (hG : HGood) : HPreK XB := by
  intro M ρ rk hM hS I j hj hjl
  have S := sInv_std hM hS
  have hRk : Rk (M.take j) rk := rk_take_all I.rank S.r0p S.z2 S.sibDec S.z1c S.uab j (by omega)
  have hC : Cons (M.take j) (drop1 M j rk) := cons_of_rk hRk
  have hStd := std_take hM j (by omega)
  have hNS : M.take j ≠ SRO := ne_SRO_of_rk hRk
  have hNE : M.take j ≠ [] := by
    intro h
    have h1 : (M.take j).length = j := by rw [List.length_take]; omega
    rw [h, List.length_nil] at h1
    omega
  obtain ⟨ρ', rk', hC', hG', hR'⟩ := hG (M.take j) hStd hNS hNE
  exact invB_of hC (good3_congr hG' (agree_of_cons hC' hC hR')) hRk

/-- The basic invariant passes to the expansions. -/
theorem expOutK_of_good (hG : HGood) (t : Nat) : ExpOutV3S XB t := by
  intro M ρ rk C hW hpW hz hs n hn
  have hl : 2 ≤ M.length := by
    obtain ⟨r, hr⟩ := parLast_of C.S.e00 C.S.r01 C.S.r12 hz
    have := par_lt M _ _ r hr
    omega
  have hNE : expand M n ≠ [] := by
    intro h
    have h1 := expand_take_prefix M hl (show 1 ≤ n by omega)
    have h2 : (M.take (M.length - 1)).length = M.length - 1 := by rw [List.length_take]; omega
    rw [← h1, h, List.take_nil, List.length_nil] at h2
    omega
  obtain ⟨σ, rkN, hC, hG', hR⟩ := hG (expand M n) (Std.exp n C.std) (expand_ne_SRO C.std n) hNE
  exact ⟨σ, rkN, invB_of hC hG' hR⟩

/-- The case `n = 1` of `HVMono` is `HDropK`. -/
theorem hDropK_of_mono (hG : HGood) (hV : HVMono) : HDropK XB := by
  intro M ρ rk hM hS hl I i hi
  have J := hPreK_of_good hG M ρ rk hM hS I (M.length - 1) (by omega) (by omega)
  exact hV M ρ rk hM hS hl I.cons I.good I.rank 1 (le_refl 1) (drop1 M (M.length - 1) rk) rk
    (by rw [expand_one]; exact J.cons) (by rw [expand_one]; exact J.good) (by rw [expand_one]; exact J.rank) i hi

/-- The case `n ≥ 2` of `HVMono` is `StepMonoV3S`. -/
theorem stepMonoK_of_mono (hV : HVMono) : StepMonoV3S XB := by
  intro M ρ rk C hW hpW hz n hn σ rkN IN i hi
  have hl : 2 ≤ M.length := by
    obtain ⟨r, hr⟩ := parLast_of C.S.e00 C.S.r01 C.S.r12 hz
    have := par_lt M _ _ r hr
    omega
  exact hV M ρ rk C.std C.ne hl C.I.cons C.I.good C.I.rank n (by omega) σ rkN IN.cons IN.good IN.rank i hi

/-- **`Cons ∧ Good3 ∧ Rk ∧ SibColW` at every standard matrix**, from `HGood` and `HVMono`. -/
theorem invB_sib_of_good_mono (hG : HGood) (hV : HVMono) :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, InvB M ρ rk ∧ SibColW M ρ :=
  invB_sib_of_good (hDropK_of_mono hG hV) (hPreK_of_good hG) (expOutK_of_good hG 0) (expOutK_of_good hG 1)
    (expOutK_of_good hG 2) (stepMonoK_of_mono hV)

/-- **The sibling comparison at every standard matrix and every valuation**, from `HGood` and `HVMono`. -/
theorem sibColW_of_good_mono (hG : HGood) (hV : HVMono) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (hC : Cons M ρ) (hR : Rk M rk) : SibColW M ρ := by
  intro p u w hu hw huw hnext hcol
  have hE : M ≠ [] := by
    rintro rfl
    have := (mem_children hu).2
    simp at this
  obtain ⟨ρ', rk', I, hW⟩ := invB_sib_of_good_mono hG hV M hM hS hE
  have hA := agree_of_cons I.cons hC I.rank
  rw [← (hA w (mem_children hw).2).2, ← (hA u (mem_children hu).2).2]
  exact hW p u w hu hw huw hnext hcol

/-- **`HSibColV3` from `HGood` and `HVMono`.** -/
theorem hSibColV3_of_good_mono (hG : HGood) (hV : HVMono) : HSibColV3 :=
  hSibColV3_of_good (hDropK_of_mono hG hV) (hPreK_of_good hG) (expOutK_of_good hG 0) (expOutK_of_good hG 1)
    (expOutK_of_good hG 2) (stepMonoK_of_mono hV)

#print axioms hPreK_of_good
#print axioms expOutK_of_good
#print axioms sibColW_of_good_mono
#print axioms hSibColV3_of_good_mono

end Ytosk.ASib.KW
