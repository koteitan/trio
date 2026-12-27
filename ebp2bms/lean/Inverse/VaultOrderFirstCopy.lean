import Inverse.VaultOrderWhole

/-! # Row-zero copies inherit the order from the source or its one-column truncation -/
namespace Ytosk.Inverse.OrderProof
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

variable (good : Regular)

-- Adapted from ASib.sibCopy_t0. Case.values and shorten suffice here.
include good in
theorem copy_zero (H : Horizontal.Case M r L) (ht : Twins M (valuation M)) (hn2 : 2 ≤ n)
    {u w : Nat} (ha : Adj (expand M n) p u w) (hxw : r+L ≤ w) :
    (valuation (expand M n)).v w ≤ (valuation (expand M n)).v u := by
  rw [H.step] at ha ⊢
  obtain ⟨hu,hw,huw,hnext,hcol,_⟩ := ha
  have hlen := H.len
  have hL := H.pos
  have hp := H.par
  have hn : 1 ≤ n := by omega
  have hW := whole good H.std ht
  have hvD := H.values hn2
  have hlN := H.length n
  have hdropr := take_sub good H.std (show r < r+L by omega) (by omega)
  let σ := valuation (Horizontal.copies M r L n)
  change σ.v w ≤ σ.v u
  -- the values in the copies
  have hval : ∀ k q, k < n → q < L → σ.v (r + (k * L + q)) =
      if k + 1 < n then (valuation M).v (r + q) else (valuation (M.take (r + L))).v (r + q) := by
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
  unfold Horizontal.copies at hu hw hnext hcol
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
      have hvu : σ.v u = (valuation M).v r := by
        have h := hval k 0 (by omega) hL
        rw [if_pos (by omega), Nat.add_zero, Nat.add_zero] at h
        rw [hukL]; exact h
      have hvw : σ.v w = if k + 1 + 1 < n then (valuation M).v r else (valuation (M.take (r + L))).v r := by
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
      have hWp := whole good (Sibling.take H.std) (shorten good H.std ht (r+L))
      apply hWp (r + q) u0 w0
      · rw [children_take, List.mem_filter]; exact ⟨hu0'.1, by simpa using hu0L⟩
      · rw [children_take, List.mem_filter]; exact ⟨hw0'.1, by simpa using hw0L⟩
      · exact hu0w0
      · intro e he hue
        rw [children_take, List.mem_filter] at he
        exact hnextM e he.1 hue
      · rw [col_take M hu0L, col_take M hw0L]; exact hcolM


#print axioms copy_zero

end Ytosk.Inverse.OrderProof

