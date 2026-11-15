/-
**The sibling comparison `HSibColV3` split into its two residual cases (agent Sib, 2026-11-15).**

Outside the inflation case (`V3ASibInfl`), `SibColU3` has exactly two cases:

- `SibR1` (canonical): `u` is upgraded from `u − 1` and topped, `w − 1` does not upgrade to `w` (then `w` is
  counted).  This is the case that `CanonHard3` reads.
- `SibR2` (untopped): `w − 1` upgrades to `w`, `w` is topped, `u` is not topped (then `u` is counted).  This is the
  first pair `(c0, next)` of the chain in `decPSibM_of_sibCol` when `c0` is not topped.

`hSibColV3_iff_R : HSibColV3 ↔ HSibR1 ∧ HSibR2`.
-/
import Ytosk.V3ASibInfl

namespace Ytosk.ASib
open T Classical
open Ytosk.V3Main.SeedPF

/-- **R1 (canonical)**: `u` is upgraded from `u − 1` and topped; `w − 1` does not upgrade to `w`; `w` is counted. -/
def SibR1 (N : Mat) (τ : Valn) : Prop :=
  ∀ p u w, u ∈ children N p → w ∈ children N p → u < w → (∀ e ∈ children N p, u < e → w ≤ e) →
    col N u = col N w → col N u ≠ bump N p →
    upg N (u - 1) = some u → topped N u = true → upg N (w - 1) ≠ some w → Counted N p w →
    (∃ j ∈ children N w, col N j = bump N w ∧ children N j ≠ []) → τ.v w ≤ τ.v u

/-- **R2 (untopped)**: `w − 1` upgrades to `w`; `w` is topped; `u` is not topped. -/
def SibR2 (N : Mat) (τ : Valn) : Prop :=
  ∀ p u w, u ∈ children N p → w ∈ children N p → u < w → (∀ e ∈ children N p, u < e → w ≤ e) →
    col N u = col N w → col N u ≠ bump N p →
    upg N (w - 1) = some w → topped N w = true → topped N u = false →
    (∃ j ∈ children N w, col N j = bump N w ∧ children N j ≠ []) → τ.v w ≤ τ.v u

def HSibR1 : Prop :=
  ∀ N σ rk, Std N → N ≠ SRO → Cons N σ → Rk N rk → Good3 N σ → SibR1 N σ

def HSibR2 : Prop :=
  ∀ N σ rk, Std N → N ≠ SRO → Cons N σ → Rk N rk → Good3 N σ → SibR2 N σ

/-- An upgraded topped column is upgraded from the previous column (`UAT`). -/
theorem upg_pred_of_isUpg_topped {N : Mat} (hUAT : UAT N) {i : Nat} (hU : isUpg N i = true)
    (hT : topped N i = true) : upg N (i - 1) = some i := by
  unfold isUpg at hU
  rw [List.any_eq_true] at hU
  obtain ⟨j, _, hu⟩ := hU
  have hu' : upg N j = some i := by simpa using hu
  by_cases hji : i = j + 1
  · subst hji; simpa using hu'
  · have := hUAT j i hu' hji
    rw [hT] at this; cases this

theorem isUpg_of_upg {N : Mat} {j i : Nat} (h : upg N j = some i) : isUpg N i = true := by
  have hj := upg_lt_len h
  unfold isUpg
  rw [List.any_eq_true]
  exact ⟨j, List.mem_range.mpr (by omega), by simpa using h⟩

/-- **`SibColU4` from its two cases.** -/
theorem sibColU4_of_R {N : Mat} {τ : Valn} (hN : Std N) (hS : N ≠ SRO)
    (h1 : SibR1 N τ) (h2 : SibR2 N τ) : SibColU4 N τ := by
  intro p u w hu hw huw hnext hcol hnotb hnotcnt hnon hA
  have hX := (sInvXJ_std hN hS).1
  have hUAT := hX.toSInv.uat
  by_cases hup : upg N (w - 1) = some w
  · -- R2
    have hTu : topped N u = false := by
      cases ht : topped N u with
      | false => rfl
      | true => exact absurd ⟨hup, ht⟩ hA
    have hcu : Counted N p u := ⟨hnotb, fun h => by rw [hTu] at h; cases h.2⟩
    have hTw : topped N w = true := by
      cases ht : topped N w with
      | true => rfl
      | false =>
        exfalso
        apply hnotcnt
        refine ⟨hcu, ?_, ?_⟩
        · rw [← hcol]; exact hnotb
        · intro h; rw [ht] at h; cases h.2
    exact h2 p u w hu hw huw hnext hcol hnotb hup hTw hTu hnon
  · -- R1
    have hcw : Counted N p w := by
      refine ⟨by rw [← hcol]; exact hnotb, ?_⟩
      rintro ⟨hU, hT⟩
      exact hup (upg_pred_of_isUpg_topped hUAT hU hT)
    have hUT : isUpg N u = true ∧ topped N u = true := by
      by_contra hn
      exact hnotcnt ⟨⟨hnotb, hn⟩, hcw⟩
    exact h1 p u w hu hw huw hnext hcol hnotb (upg_pred_of_isUpg_topped hUAT hUT.1 hUT.2) hUT.2 hup hcw hnon

/-- **`HSibColV3` from the two residual cases.** -/
theorem hSibColV3_of_R (h1 : HSibR1) (h2 : HSibR2) : HSibColV3 :=
  hSibColV3_of_4 (fun N σ rk hN hS hC hR hG =>
    sibColU4_of_R hN hS (h1 N σ rk hN hS hC hR hG) (h2 N σ rk hN hS hC hR hG))

/-- The two cases are instances of `SibColU3` (no strengthening). -/
theorem sibR1_of_3 {N : Mat} {τ : Valn} (h : SibColU3 N τ) : SibR1 N τ := by
  intro p u w hu hw huw hnext hcol hnotb hupu hTu _ _ hnon
  exact h p u w hu hw huw hnext hcol hnotb (fun hc => hc.1.2 ⟨isUpg_of_upg hupu, hTu⟩) hnon

theorem sibR2_of_3 {N : Mat} {τ : Valn} (h : SibColU3 N τ) : SibR2 N τ := by
  intro p u w hu hw huw hnext hcol hnotb hupw hTw _ hnon
  exact h p u w hu hw huw hnext hcol hnotb (fun hc => hc.2.2 ⟨isUpg_of_upg hupw, hTw⟩) hnon

theorem hSibColV3_iff_R : HSibColV3 ↔ HSibR1 ∧ HSibR2 :=
  ⟨fun h => ⟨fun N σ rk hN hS hC hR hG => sibR1_of_3 (h N σ rk hN hS hC hR hG),
      fun N σ rk hN hS hC hR hG => sibR2_of_3 (h N σ rk hN hS hC hR hG)⟩,
    fun h => hSibColV3_of_R h.1 h.2⟩

#print axioms hSibColV3_of_R
#print axioms hSibColV3_iff_R

end Ytosk.ASib
