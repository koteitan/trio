/-
**S2 and S3 in the exceptional cases, with the facts of the weak route as premises
（2026-11-15、agents/…/t0-seeds）。**

`T0SeedS2R`・`T0SeedS3R`（V3AT0SeedMono）の前件を、落とす補題の結論と入力から分かる事実に置き換えた残り。

- `T0SeedS2R2`: S2 で、
  - `r` の子 `k < x` が弱く変わる: `o_τ(k) ≠ o_M(k)`、`WkVA (v_τ(k)) (v_M(k))`、`WCSP2 M ρ k (v_τ(k))`、`CntX M ρ k`、または
  - `g` で落とす側の吸収が破れる: そのとき `WkVA (v_τ(g)) (v_M(g))`、`WCSP2 M ρ g (v_τ(g))`、`CL M g = []`。
- `T0SeedS3R2`: S3 で、
  - `r` での落としが弱い葉: `CntX M ρ r`、`o_τ(r) = ψ_{w′}(0)`、`WkVA w′ (v_M(r))`、`WCS2 (v_M(g)) w′`、または
  - `p` で落とす側の吸収が破れる（上と同じ 3 つの事実つき）。
- `t0SeedS2R_of_R2`・`t0SeedS3R_of_R2`: `StepCtx3` と `DropInputsV3` のもとで `R2` から `R`
  （`PV2` の弱い場合、`po_lhd_or_weak2`、`weak_of_absDrop_fail`）。
- `hSeeds_of_R2`: `HDropInputsV3` と `T0SeedS2R2`・`T0SeedS3R2` から `hSeeds`。
-/
import Ytosk.V3AT0AbsWeak

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW Ytosk.WfT2X

set_option linter.unusedVariables false

/-- **Residual: S2 in the exceptional cases, with the facts of the weak route.** -/
def T0SeedS2R2 (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ →
    ∀ g, par M 0 r = some g → col M r = bump M g → entry M 1 g ≠ 0 → entry M 2 g ≠ 0 →
      ((∃ k ∈ children M r, k < r + L ∧ τ.o k ≠ ρ.o k ∧ WkVA (τ.v k) (ρ.v k) ∧ WCSP2 M ρ k (τ.v k) ∧
          CntX M ρ k) ∨
        (¬ AbsDropAt M (r + L) ρ τ g ∧ WkVA (τ.v g) (ρ.v g) ∧ WCSP2 M ρ g (τ.v g) ∧ CL M g = [])) →
      Lhd z (σ.v g) (ρ.v g)

/-- **Residual: S3 in the exceptional cases, with the facts of the weak route.** -/
def T0SeedS3R2 (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ →
    ∀ g, par M 0 r = some g → ∀ pp, par M 0 g = some pp → entry M 1 pp ≠ 0 → entry M 2 pp ≠ 0 →
      col M g = bump M pp →
      ((CntX M ρ r ∧ ∃ w', τ.o r = psi w' z z ∧ WkVA w' (ρ.v r) ∧ WCS2 (ρ.v g) w' ∧
          isOT (psi w' z z) = true) ∨
        (¬ AbsDropAt M (r + L) ρ τ pp ∧ WkVA (τ.v pp) (ρ.v pp) ∧ WCSP2 M ρ pp (τ.v pp) ∧ CL M pp = [])) →
      Lhd z (σ.v pp) (ρ.v pp)

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
  (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
  (he1 : entry M 1 (r + L) = 0) (R : DropInputsV3 M ρ rk)
include C hlen hL hp he1 R

/-- The failing drop-side absorption at a column `i < r`, for an arbitrary valuation `τ` of `M.take x`. -/
theorem weak_of_absDrop_failT {τ : Valn} (hτ : Cons (M.take (r + L)) τ) {i : Nat} (hi : i < r)
    (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0) (hA : ¬ AbsDropAt M (r + L) ρ τ i) :
    ¬ AbsDropAt M (r + L) ρ τ i ∧ WkVA (τ.v i) (ρ.v i) ∧ WCSP2 M ρ i (τ.v i) ∧ CL M i = [] := by
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hag := agree_of_cons hτ I1.cons I1.rank
  have hτv : τ.v i = (drop1 M (r + L) rk).v i := (hag i (by rw [hlT]; omega)).2
  have hA' : ¬ AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) i := by
    intro h'; apply hA
    unfold AbsDropAt at h' ⊢
    rw [bumpW_congr hag i]; exact h'
  obtain ⟨hw1, hw2, hw3⟩ := weak_of_absDrop_fail C hlen hL hp he1 R hi h1 h2 hA'
  rw [← hτv] at hw1 hw2
  exact ⟨hA, hw1, hw2, hw3⟩

/-- **`T0SeedS2R` from `T0SeedS2R2`.** -/
theorem t0SeedS2R_of_R2 (h : T0SeedS2R2 M ρ r L) : T0SeedS2R M ρ r L := by
  intro τ hτ n hn σ hCN g hg hjb h1 h2 hcase
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hag := agree_of_cons hτ I1.cons I1.rank
  have hτv : ∀ k, k < r + L → τ.v k = (drop1 M (r + L) rk).v k := fun k hk =>
    (hag k (by rw [hlT]; exact hk)).2
  have hD := C.drop (show 2 ≤ M.length from by omega)
  have hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rk) i ∧ PV2 M ρ (drop1 M (r + L) rk) i := by
    have h' := hD.1
    rwa [show M.length - 1 = r + L from by omega] at h'
  have hgr : g < r := par_lt M 0 r g hg
  apply h τ hτ n hn σ hCN g hg hjb h1 h2
  rcases hcase with ⟨k, hk, hkx, hne, hnl⟩ | hA
  · left
    refine ⟨k, hk, hkx, hne, ?_⟩
    have hpv := (hdrop k hkx).2.1
    rw [← hτv k hkx] at hpv
    rcases hpv with hl | hw
    · exact absurd hl hnl
    · exact hw
  · exact Or.inr (weak_of_absDrop_failT C hlen hL hp he1 R hτ hgr h1 h2 hA)

/-- **`T0SeedS3R` from `T0SeedS3R2`.** -/
theorem t0SeedS3R_of_R2 (h : T0SeedS3R2 M ρ r L) : T0SeedS3R M ρ r L := by
  intro τ hτ n hn σ hCN g hg pp hpg h1 h2 hjb hcase
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hag := agree_of_cons hτ I1.cons I1.rank
  have hτo : τ.o r = (drop1 M (r + L) rk).o r := (hag r (by rw [hlT]; omega)).1
  have IC := coreC C.S C.I
  have hDC := t0DropF2_step C hlen hL hp he1
  have K := t0NCtx2 IC hDC hlen hL hp he1 hn hCN
  have hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rk) i ∧ PV2 M ρ (drop1 M (r + L) rk) i := by
    have h' := hDC.po
    rwa [show M.length - 1 = r + L from by omega] at h'
  have hgr : g < r := par_lt M 0 r g hg
  have hpg' : pp < g := par_lt M 0 g pp hpg
  apply h τ hτ n hn σ hCN g hg pp hpg h1 h2 hjb
  rcases hcase with hnl | hA
  · left
    have hnl' : ¬ Lhd z ((drop1 M (r + L) rk).o r) (ρ.o r) := by rw [← hτo]; exact hnl
    rcases po_lhd_or_weak2 IC.cons IC.good K.C1 (by omega) (by omega) (hdrop r (by omega)).1
        (hdrop r (by omega)).2 hg K.nz K.lt with hl | ⟨hCX, hweak⟩
    · exact absurd hl hnl'
    · refine ⟨hCX, ?_⟩
      rw [hτo]; exact hweak
  · exact Or.inr (weak_of_absDrop_failT C hlen hL hp he1 R hτ (by omega) h1 h2 hA)

end

/-- **The hypothesis `hSeeds` of `translation_order_res30`** from the drop inputs and S2, S3 in their exceptional
cases, with the facts of the weak route as premises. -/
theorem hSeeds_of_R2 (hDI : HDropInputsV3)
    (h2 : T0AtV3 (fun M ρ r L => T0SeedS2R2 M ρ r L)) (h3 : T0AtV3 (fun M ρ r L => T0SeedS3R2 M ρ r L)) :
    T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ) :=
  hSeeds_of_R hDI
    (fun M ρ rk C r L hlen hL hp he1 => t0SeedS2R_of_R2 C hlen hL hp he1
      (hDI M ρ rk C.std C.ne (by omega) C.I) (h2 M ρ rk C r L hlen hL hp he1))
    (fun M ρ rk C r L hlen hL hp he1 => t0SeedS3R_of_R2 C hlen hL hp he1
      (hDI M ρ rk C.std C.ne (by omega) C.I) (h3 M ρ rk C r L hlen hL hp he1))

end Ytosk.AT0

#print axioms Ytosk.AT0.hSeeds_of_R2
