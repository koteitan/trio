import Inverse.VaultOrderRead

/-! # Under regularity the low reads and both copied subscripts agree -/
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

-- Adapted from ASib.sibCopy_t1_step using keep in place of the stronger prefix invariant.
open WfAbsW WfT2X WfExQ1 WfExQ2 V3Main
include good in
theorem copy_one {d0 u w : Nat} (H : Pivot.Case M r L d0) (hn : 2 ≤ n)
    (ht : Twins (expand M (n-1)) (valuation (expand M (n-1))))
    (ha : Adj (expand M n) p u w) (hxw : r+L ≤ w) :
    (valuation (expand M n)).v w ≤ (valuation (expand M n)).v u := by
  rw [H.step] at ha ht ⊢
  obtain ⟨hu,hw,huw,hnext,hcol,_⟩ := ha
  have hlen := H.len
  have hL0 := H.pos
  have hA := H.anc
  have hd0e := H.delta
  have S := H.inv
  have hr := H.par
  have hx2 := H.zero
  have hN := H.standard_step n
  have hP := H.standard_step (n-1)
  have hCN := consistent hN.1 hN.2
  have hCP := consistent hP.1 hP.2
  have hWP := whole good hP ht
  obtain ⟨rkN,hRN⟩ := rk_std hN.1 hN.2
  let σ := valuation (TRIO.gexp M r L d0 0 n)
  let ρP := valuation (TRIO.gexp M r L d0 0 (n-1))
  have hlN := len_N (d0 := d0) hlen hn
  have hlP := len_P (d0 := d0) (n := n) hlen
  have hn1L : L ≤ (n - 1) * L := Nat.le_mul_of_pos_left L (by omega)
  have hprefix := gexp_take_prev (d0 := d0) (d1 := 0) hlen hL0 (show 1 ≤ n by omega)
  -- the low reads have the same `v` in `N` and in `P`
  have hlow : ∀ g, g ≤ r → ∀ a, a < (n - 1) * L →
      (par (TRIO.gexp M r L d0 0 (n - 1)) 1 (r + a) = some g ∨
        upg (TRIO.gexp M r L d0 0 (n - 1)) (r + a) = some g) → σ.v g = ρP.v g := by
    intro g hg a ha h
    have hread : par (TRIO.gexp M r L d0 0 n) 1 (r + a) = some g ∨
        (upg (TRIO.gexp M r L d0 0 n) (r + a) = some g ∧ g ≠ r + a + 1 ∧ r + a + 1 < r + (n-1)*L) := by
      rcases h with h | h
      · left
        rw [← par_take (TRIO.gexp M r L d0 0 n) 1 (r + a) (show r + a < r + (n - 1) * L by omega), hprefix]
        exact h
      · right
        have hlt := upg_lt_len h
        rw [hlP] at hlt
        refine ⟨?_, by omega,by omega⟩
        rw [← upg_take (TRIO.gexp M r L d0 0 n) (show r + a + 1 < r + (n - 1) * L by omega), hprefix]
        exact h
    have hh := keep good hN (by omega : r+a < r+(n-1)*L) (by rw [hlN];omega) hread
    rw [hprefix] at hh
    exact hh
  have hcv := copy_vals_t1 hlen hL0 hA hd0e hn S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hr hx2 hCN hRN hCP hlow
  have hwN : w < r + L + (n - 1) * L := by have := (mem_children hw).2; rw [hlN] at this; exact this
  have hpw := (mem_children hw).1
  rcases Nat.eq_or_lt_of_le (show r + L ≤ w by omega) with hwx | hwx
  · -- `w` is the copy root: no such pair
    exfalso
    subst hwx
    have hch := children_N_lt hlen hL0 hA hd0e hn (show p < r + L by omega)
    rw [hch] at hu hw hnext
    obtain ⟨A, B, hsplit⟩ := consec_split (children_sorted _ p) hu hw huw
      (fun e he hbet => by have := hnext e he hbet.1; omega)
    have hle := S.sibDec p A B u (r + L) hsplit
    have hcu : col (TRIO.gexp M r L d0 0 n) u = col M u := col_gexp_pre hlen (show 1 ≤ n by omega) huw
    have hcx := col_copy (d0 := d0) hlen hL0 hn (a := 0) (by omega)
    rw [Nat.add_zero, Nat.add_zero, entry_gexp_pre hlen (show 1 ≤ n - 1 by omega) 0 (by omega),
      entry_gexp_pre hlen (show 1 ≤ n - 1 by omega) 1 (by omega),
      entry_gexp_pre hlen (show 1 ≤ n - 1 by omega) 2 (by omega)] at hcx
    rw [hcu, hcx, col_eq_entries] at hcol
    simp only [Prod.mk.injEq] at hcol
    rw [col_eq_entries, col_eq_entries] at hle
    unfold colLe at hle
    simp only at hle
    have := par1_entry_lt hr
    omega
  · obtain ⟨w', hw'⟩ : ∃ w', w = w' + L := ⟨w - L, by omega⟩
    subst hw'
    have hw'r : r < w' := by omega
    have hw'P : w' < r + (n - 1) * L := by omega
    obtain ⟨p', hp', hp'r⟩ := parP_ge hlen hL0 hA hd0e hn (j := w' - r) (by omega) (by omega)
    rw [show r + (w' - r) = w' by omega] at hp'
    have hp'w := par_lt _ 0 w' p' hp'
    have hw'ch : w' ∈ children (TRIO.gexp M r L d0 0 (n - 1)) p' :=
      mem_children_iff.mpr ⟨by rw [hlP]; exact hw'P, hp'⟩
    have hchN := children_shift hlen hL0 hA hd0e hn (p := p' - r) (by omega)
    rw [show r + (p' - r) = p' by omega] at hchN
    have hwch : w' + L ∈ children (TRIO.gexp M r L d0 0 n) (r + L + (p' - r)) := by
      rw [hchN]; exact List.mem_map.mpr ⟨w', hw'ch, rfl⟩
    have hpeq : p = r + L + (p' - r) := by
      have h1 := (mem_children_iff.mp hw).2
      have h2' := (mem_children_iff.mp hwch).2
      rw [h1] at h2'; exact Option.some.inj h2'
    subst hpeq
    rw [hchN] at hu hnext
    obtain ⟨u', hu'ch, huu⟩ := List.mem_map.mp hu
    subst huu
    have hu'w' : u' < w' := by omega
    have hu'p := (mem_children hu'ch).1
    have hu'P : u' < r + (n - 1) * L := by omega
    have hnextP : ∀ e ∈ children (TRIO.gexp M r L d0 0 (n - 1)) p', u' < e → w' ≤ e := by
      intro e he hue
      have := hnext (e + L) (List.mem_map.mpr ⟨e, he, rfl⟩) (by omega)
      omega
    have hcu := col_copy (d0 := d0) hlen hL0 hn (a := u' - r) (by omega)
    have hcw := col_copy (d0 := d0) hlen hL0 hn (a := w' - r) (by omega)
    rw [show r + L + (u' - r) = u' + L by omega, show r + (u' - r) = u' by omega] at hcu
    rw [show r + L + (w' - r) = w' + L by omega, show r + (w' - r) = w' by omega] at hcw
    rw [hcu, hcw] at hcol
    simp only [Prod.mk.injEq] at hcol
    obtain ⟨hc0, hc1, hc2⟩ := hcol
    have hcolP : col (TRIO.gexp M r L d0 0 (n - 1)) u' = col (TRIO.gexp M r L d0 0 (n - 1)) w' := by
      rw [col_eq_entries, col_eq_entries, hc1, hc2, show entry (TRIO.gexp M r L d0 0 (n - 1)) 0 u' =
        entry (TRIO.gexp M r L d0 0 (n - 1)) 0 w' by omega]
    have hP := hWP p' u' w' hu'ch hw'ch hu'w' hnextP hcolP
    have hvu := (hcv (u' - r) (by omega)).2
    have hvw := (hcv (w' - r) (by omega)).2
    rw [show r + L + (u' - r) = u' + L by omega, show r + (u' - r) = u' by omega] at hvu
    rw [show r + L + (w' - r) = w' + L by omega, show r + (w' - r) = w' by omega] at hvw
    rw [hvu, hvw]
    exact hP


#print axioms copy_one

end Ytosk.Inverse.OrderProof

