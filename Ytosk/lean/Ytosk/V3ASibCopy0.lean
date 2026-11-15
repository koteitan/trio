/-
**The sibling comparison of the copy pairs at `t = 0` (agent Sib, 2026-11-15).**

For `t = 0` the copies of the bad part are exact (`N = M.take r ++ B^n`) and the values of `v` in them are explicit
(`t0_vals`): in a copy `k < n − 1`, `σ.v (r + kL + q) = ρ.v (r + q)`; in the last copy the value is that of
`M.take x`.  A pair below a copy column is the shift of a pair of `M` (or of `M.take x` in the last copy); a pair
of copy roots has `v_N(w) ∈ {ρ.v r, ρ′.v r}` and `v_N(u) = ρ.v r`.  So `SibCopyV3` holds at the steps of type
`t = 0` (`sibCopy_t0`), and `SibCopyU4` is left at `t = 1, 2` (`SibCopyU12`).
-/
import Ytosk.V3ASibMono0

namespace Ytosk.ASib
open T Classical Ytosk.WfAbsW Ytosk.WfT2X WfExQ1 WfExQ2 WfT2X WfAbsW
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false

/-- **The copy pairs at a step of type `t = 0`.** -/
theorem sibCopy_t0 (hD : HDropV3) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hW : SibColW M ρ) (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (hs : TRIO.srow M (M.length - 1) = 0) {n : Nat} (hn2 : 2 ≤ n) {σ : Valn} {rkN : Bool → Nat → Nat}
    (IN : Inv3V3 (expand M n) σ rkN) {p u w : Nat}
    (hu : u ∈ children (expand M n) p) (hw : w ∈ children (expand M n) p) (huw : u < w)
    (hnext : ∀ e ∈ children (expand M n) p, u < e → w ≤ e)
    (hcol : col (expand M n) u = col (expand M n) w) (hxw : M.length - 1 ≤ w) : σ.v w ≤ σ.v u := by
  obtain ⟨r, L, hlen, hL, hp, he1, hexp⟩ := t0_shapeS C.S hz hs
  have hCN := IN.cons
  have hRN := IN.rank
  rw [hexp n] at hCN hRN hu hw hnext hcol
  have S := C.S
  have I := C.I
  have hn : 1 ≤ n := by omega
  have hx2 : entry M 2 (r + L) = 0 := S.r12 _ he1
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hoff := chg_off hlen I.cons I.good I1.cons I1.rank
  have hvD := t0_vals hlen hL hp hn S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hn2 (depLike_depX M (r + L))
    (read_not_dep hlen hL hp S.r0p S.z2 S.sibDec S.z1c S.uat S.uab) I.cons I.good I1.cons
    (fun i hi h => (hoff i hi).2 h) hCN hRN
  have hlN : (TRIO.gexp M r L 0 0 n).length = r + n * L := lenN0 hlen hn
  have hdropr : (drop1 M (r + L) rk).v r ≤ ρ.v r := by
    have h := v_le_of_dropV3 (C.drop (by omega)) r (by omega)
    rwa [show M.length - 1 = r + L from by omega] at h
  -- the values in the copies
  have hval : ∀ k q, k < n → q < L → σ.v (r + (k * L + q)) =
      if k + 1 < n then ρ.v (r + q) else (drop1 M (r + L) rk).v (r + q) := by
    intro k q hk hq
    have hkL : k * L + L ≤ n * L := by
      have := Nat.mul_le_mul_right L (show k + 1 ≤ n by omega); rw [Nat.succ_mul] at this; exact this
    rw [(hvD _ (by rw [hlN]; omega)).2 (fun h => by omega)]
    by_cases hk1 : k + 1 < n
    · rw [if_pos hk1, tau_v_mid hk1 hq]
    · rw [if_neg hk1]
      have hkn : k = n - 1 := by omega
      subst hkn
      exact tau_v_last hq
  have hwN : w < r + n * L := by have := (mem_children hw).2; rw [hlN] at this; exact this
  have hpu := (mem_children hu).1
  rcases Nat.lt_or_ge p r with hpr | hpr
  · -- `p < r`: `p` is the parent of `r` and `u`, `w` are consecutive copy roots
    by_cases hg : par M 0 r = some p
    · have hch := children_g0 hlen hL hp hn hg
      rw [hch] at hu hw hnext
      have hgl : ∀ c ∈ children M p, c ≤ r := fun c hc => children_g_le hlen hL hp hg hc
      rcases List.mem_append.mp hw with hwM | hwR
      · have := hgl w hwM; omega
      obtain ⟨k, hk, hwk⟩ := List.mem_map.mp hwR
      have hk' : k < n - 1 := List.mem_range.mp hk
      have hsucc : (k + 1) * L = k * L + L := Nat.succ_mul k L
      have hpred : r + k * L ∈ children M p ++ (List.range (n - 1)).map (fun k => r + (k + 1) * L) := by
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · subst hk0
          apply List.mem_append_left
          rw [Nat.zero_mul, Nat.add_zero]
          exact mem_children_iff.mpr ⟨by omega, hg⟩
        · apply List.mem_append_right
          exact List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hk0]⟩
      have hukL : u = r + k * L := by
        have h1 : r + k * L ≤ u := by
          by_contra hlt
          have := hnext (r + k * L) hpred (by omega)
          omega
        rcases List.mem_append.mp hu with huM | huR
        · have := hgl u huM
          omega
        · obtain ⟨j, _, huj⟩ := List.mem_map.mp huR
          have hjs : (j + 1) * L = j * L + L := Nat.succ_mul j L
          have hjk : j + 1 = k := by
            have h2 : (j + 1) * L < (k + 1) * L := by omega
            have h3 : k * L ≤ (j + 1) * L := by omega
            have h4 := Nat.lt_of_mul_lt_mul_right h2
            have h5 := Nat.le_of_mul_le_mul_right h3 hL
            omega
          rw [← huj, hjk]
      have hvu : σ.v u = ρ.v r := by
        have h := hval k 0 (by omega) hL
        rw [if_pos (by omega), Nat.add_zero, Nat.add_zero] at h
        rw [hukL]; exact h
      have hvw : σ.v w = if k + 1 + 1 < n then ρ.v r else (drop1 M (r + L) rk).v r := by
        have h := hval (k + 1) 0 (by omega) hL
        rw [Nat.add_zero, Nat.add_zero] at h
        rw [← hwk]; exact h
      rw [hvu, hvw]
      split
      · exact le_refl _
      · exact hdropr
    · have hch := children_pre0 hlen hL hp hn hpr hg
      rw [hch] at hw
      have hwM := (mem_children hw).2
      have hwx : w = r + L := by omega
      rw [hwx] at hw
      have := (mem_children_iff.mp hw).2
      rw [hp] at this
      cases this
      omega
  · -- `p` is a copy column: the pair is the shift of a pair of `M`
    obtain ⟨k, q, hk, hq, hpk⟩ := copy_decomp hL hpr (show p < r + n * L by omega)
    subst hpk
    have hch := children_copy0 hlen hL hp hn hk hq
    rw [hch] at hu hw hnext
    obtain ⟨u0, hu0, huu⟩ := List.mem_map.mp hu
    obtain ⟨w0, hw0, hww⟩ := List.mem_map.mp hw
    have hu0' := List.mem_filter.mp hu0
    have hw0' := List.mem_filter.mp hw0
    have hu0L : u0 < r + L := by simpa using hu0'.2
    have hw0L : w0 < r + L := by simpa using hw0'.2
    have hu0r := (mem_children hu0'.1).1
    have hw0r := (mem_children hw0'.1).1
    have hsh : ∀ t, r ≤ t → shk r (k * L) t = r + (k * L + (t - r)) := by
      intro t ht; unfold shk; rw [if_pos ht]; omega
    have huE : u = r + (k * L + (u0 - r)) := by rw [← huu, hsh u0 (by omega)]
    have hwE : w = r + (k * L + (w0 - r)) := by rw [← hww, hsh w0 (by omega)]
    have hu0w0 : u0 < w0 := by omega
    have hcolM : col M u0 = col M w0 := by
      have h1 := col_copy0 hlen (M := M) (n := n) hk (show u0 - r < L by omega)
      have h2 := col_copy0 hlen (M := M) (n := n) hk (show w0 - r < L by omega)
      rw [← huE, show r + (u0 - r) = u0 by omega] at h1
      rw [← hwE, show r + (w0 - r) = w0 by omega] at h2
      rw [← h1, ← h2]; exact hcol
    have hnextM : ∀ e ∈ children M (r + q), u0 < e → w0 ≤ e := by
      intro e he hue
      by_cases heL : e < r + L
      · have hmem : shk r (k * L) e ∈ ((children M (r + q)).filter (fun c => decide (c < r + L))).map
            (shk r (k * L)) :=
          List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simpa using heL⟩, rfl⟩
        have := hnext _ hmem (by rw [hsh e (by omega), huE]; omega)
        rw [hsh e (by omega), hwE] at this
        omega
      · omega
    have hvu := hval k (u0 - r) hk (by omega)
    have hvw := hval k (w0 - r) hk (by omega)
    rw [← huE, show r + (u0 - r) = u0 by omega] at hvu
    rw [← hwE, show r + (w0 - r) = w0 by omega] at hvw
    rw [hvu, hvw]
    by_cases hk1 : k + 1 < n
    · rw [if_pos hk1, if_pos hk1]
      exact hW (r + q) u0 w0 hu0'.1 hw0'.1 hu0w0 hnextM hcolM
    · rw [if_neg hk1, if_neg hk1]
      have hWp := sibColW_prefix hD C.std C.ne C.I C.pre hW (r + L) (by omega) (by omega)
      apply hWp (r + q) u0 w0
      · rw [children_take, List.mem_filter]; exact ⟨hu0'.1, by simpa using hu0L⟩
      · rw [children_take, List.mem_filter]; exact ⟨hw0'.1, by simpa using hw0L⟩
      · exact hu0w0
      · intro e he hue
        rw [children_take, List.mem_filter] at he
        exact hnextM e he.1 hue
      · rw [col_take M hu0L, col_take M hw0L]; exact hcolM

/-- **`SibCopyU4` at the steps of type `t = 1` and `t = 2`.** -/
def SibCopyU12 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → SibColW M ρ → col M (M.length - 1) ≠ (0, 0, 0) →
    TRIO.srow M (M.length - 1) ≠ 0 → ∀ n, 2 ≤ n →
    ∀ σ rkN, Inv3V3 (expand M n) σ rkN → ∀ p u w, u ∈ children (expand M n) p →
      w ∈ children (expand M n) p → u < w → (∀ e ∈ children (expand M n) p, u < e → w ≤ e) →
      col (expand M n) u = col (expand M n) w → col (expand M n) u ≠ bump (expand M n) p →
      ¬ (Counted (expand M n) p u ∧ Counted (expand M n) p w) →
      (∃ j ∈ children (expand M n) w, col (expand M n) j = bump (expand M n) w ∧
        children (expand M n) j ≠ []) →
      ¬ (upg (expand M n) (w - 1) = some w ∧ topped (expand M n) u = true) →
      M.length - 1 ≤ w → σ.v w ≤ σ.v u

/-- `SibCopyU4` from its part at `t = 1, 2`; the part at `t = 0` is `sibCopy_t0`. -/
theorem sibCopyU4_of_12 (hD : HDropV3) (h12 : SibCopyU12) : SibCopyU4 := by
  intro M ρ rk C hW hz n hn σ rkN IN p u w hu hw huw hnext hcol hb hc hnon hA hxw
  by_cases hs : TRIO.srow M (M.length - 1) = 0
  · exact sibCopy_t0 hD C hW hz hs hn IN hu hw huw hnext hcol hxw
  · exact h12 M ρ rk C hW hz hs n hn σ rkN IN p u w hu hw huw hnext hcol hb hc hnon hA hxw

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP in
/-- **`HSibColV3` from the other order residuals, step monotonicity at the pairs for `t = 1`, and the copy
pairs for `t = 1, 2`.** -/
theorem hSibColV3_of_route4 (h1 : StepMonoSib1) (hCopy12 : SibCopyU12) : HSibColV3 :=
  hSibColV3_of_route3 hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    h1 (sibCopyU4_of_12 (hDropV3_of_inputs hDI) hCopy12)

end

#print axioms sibCopy_t0
#print axioms hSibColV3_of_route4

end Ytosk.ASib
