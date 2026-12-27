import Inverse.VaultRegularSiblings

/-! # Sibling order of the copied columns with local regularity hypotheses -/
namespace Ytosk.Inverse.Regularity
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

open Truncation (Outputs)
open Pivot Pivot.Local


namespace LocalOrder
open OrderProof (Adj Below)
variable (good : Terms)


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
  have hW := whole H.std H.good ht
  have hvD := H.values hn2
  have hlN := H.length n
  have hdropr := take_sub good H.std H.good (show r < r+L by omega) (by omega)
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
      have hWp := whole (Sibling.take H.std) (shorter good H.std H.good (r+L)).1
        (shorten good H.std H.good ht (r+L))
      apply hWp (r + q) u0 w0
      · rw [children_take, List.mem_filter]; exact ⟨hu0'.1, by simpa using hu0L⟩
      · rw [children_take, List.mem_filter]; exact ⟨hw0'.1, by simpa using hw0L⟩
      · exact hu0w0
      · intro e he hue
        rw [children_take, List.mem_filter] at he
        exact hnextM e he.1 hue
      · rw [col_take M hu0L, col_take M hw0L]; exact hcolM


#print axioms copy_zero




-- Adapted from ASib.sibCopy_t1_step using keep in place of the stronger prefix invariant.
open WfAbsW WfT2X WfExQ1 WfExQ2 V3Main
include good in
theorem copy_one {d0 u w : Nat} (H : Pivot.Case M r L d0) (hn : 2 ≤ n)
    (hGP : Good3 (expand M (n-1)) (valuation (expand M (n-1))))
    (ht : Twins (expand M (n-1)) (valuation (expand M (n-1))))
    (ha : Adj (expand M n) p u w) (hxw : r+L ≤ w) :
    (valuation (expand M n)).v w ≤ (valuation (expand M n)).v u := by
  rw [H.step] at ha ht hGP ⊢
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
  have hWP := whole hP hGP ht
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
    have hh := Thin.Proved.Ytosk.Inverse.OrderProof.keep good hN (by omega : r+a < r+(n-1)*L) (by rw [hlN];omega) hread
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




-- Adapted from ASib.sibCopy_t2_step with the copy hypotheses from Case and take_sub.
open WfAbsW WfT2X WfExQ1 WfExQ2 V3Main
include good in
theorem copy_two {u w : Nat} (H : ThirdRow.Case M r L) (hn : 2 ≤ n)
    (gn : Good3 (expand M n) (valuation (expand M n)))
    (hGP : Good3 (expand M (n-1)) (valuation (expand M (n-1))))
    (ht : Twins (expand M (n-1)) (valuation (expand M (n-1))))
    (ha : Adj (expand M n) p u w) (hxw : r+L ≤ w) :
    (valuation (expand M n)).v w ≤ (valuation (expand M n)).v u := by
  have hlen := H.len
  have hL0 := H.pos
  have hA := H.anc
  obtain ⟨d0,d1,hd0p,hd1p,hd0e,hd1e⟩ := H.delta
  have he2r := H.heights.1
  have hgx : TRIO.le1 M r (r+L) := by
    obtain ⟨_,_,_,_,hl,_⟩ := (par2_iff M (by omega : r+L < M.length)).mp H.par
    exact hl
  have hN := H.standard_step n
  have hP := H.standard_step (n-1)
  have hWP := whole hP hGP ht
  have hp := H.parent hn
  have hsize := (H.cut hn).size
  rw [H.step hd0e hd1e n,H.step hd0e hd1e (n-1)] at *
  obtain ⟨hu,hw,huw,hnext,hcol,_,he⟩ := ha
  have he2w := ne_of_eq_of_ne he (by decide : (1:Nat) ≠ 0)
  have hCN := consistent hN.1 hN.2
  have hCP := consistent hP.1 hP.2
  obtain ⟨rkN,hRN⟩ := rk_std hN.1 hN.2
  obtain ⟨rkP,hRP⟩ := rk_std hP.1 hP.2
  have hXN := (sInvXJ_std hN.1 hN.2).1.toSInv
  obtain ⟨hXP,hJ⟩ := sInvXJ_std hP.1 hP.2
  have hSDP := hXP.loc.1
  have hBEP := hXP.toSInv.bumpE2
  have hX := (sInvXJ_std H.std.1 H.std.2).1
  have hlN : (TRIO.gexp M r L d0 d1 n).length = r + n * L := TRIO.gexp_length hlen
  have hlP : (TRIO.gexp M r L d0 d1 (n - 1)).length = r + (n - 1) * L := TRIO.gexp_length hlen
  have hnL : n * L = (n - 1) * L + L := by rw [← Nat.succ_mul, show (n - 1).succ = n by omega]
  have hn1L : L ≤ (n - 1) * L := Nat.le_mul_of_pos_left L (by omega)
  have hKV := t2GuardVal_of hXP hJ hCP hGP
    (by rw [entry_gexp_pre hlen (by omega) 2 (by omega : r < r+L)];exact he2r)
    (fun c hc hl => by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hc
      rw [hlP] at hl
      exact ancP_r hlen hL0 hA hd0e hn hd0p hd1p hgx (a:=a) (by omega))
  have hB' := t2Base_gexp hlen hL0 hA hd0e hn hd0p hd1p hgx he2r hX.loc.2.2.2 H.inv.uat
    hXN.uat hXP.toSInv.uat (consistent H.std.1 H.std.2) hCN hRN hCP hRP
  have hV' := gn.ot_v _ hsize
  have hle := take_sub good hN gn (by omega : r < r+(n-1)*L) (by rw [hlN];omega)
  rw [gexp_take_prev hlen hL0 (by omega)] at hle
  have hVV := hle.trans_lt (v_par1_lt hCN gn hRN _ _ _ le_rfl hsize
    (by have := par1_entry_lt hp;omega) hp)
  have hK := t2GuardKids_gexp hlen hL0 hA hd0e hn hd0p hd1p hgx he2r hBEP
  have hRK := t2RootKids_gexp hlen hL0 hA hd0e hn hd0p hd1p hgx he2r hX.r0p hX.loc.1
  have hF := copy_facts_gexp hlen hL0 hA hd0e hn hd0p hd1p hgx he2r hBEP hCN hCP hGP hRP hK hKV hRK hB' hV' hVV
  -- `w` is not the copy root
  have hwN : w < r + n * L := by have := (mem_children hw).2; rw [hlN] at this; exact this
  have hwx : w ≠ r + L := by
    intro h
    apply he2w
    have h1 := e2_copy2 (d1 := d1) hlen hL0 hA hd0e hn (a := 0) (by omega)
    rw [Nat.add_zero, Nat.add_zero, entry_gexp_pre hlen (show 1 ≤ n - 1 by omega) 2 (by omega)] at h1
    rw [h, h1]; exact he2r
  -- the parent of `w − L` in `P`
  obtain ⟨w', hw'⟩ : ∃ w', w = w' + L := ⟨w - L, by omega⟩
  subst hw'
  have hw'r : r < w' := by omega
  have hw'P : w' < r + (n - 1) * L := by omega
  have hAw' : Anc0 (TRIO.gexp M r L d0 d1 (n - 1)) r w' := by
    have h := ancP_r hlen hL0 hA hd0e hn hd0p hd1p hgx (a := w' - r) (by omega)
    rwa [show r + (w' - r) = w' by omega] at h
  obtain ⟨p', hp'⟩ := par0_of_anc hAw' (by omega)
  have hp'r : r ≤ p' := by
    by_contra h
    exact copyP_not_child2 hlen hL0 hA hd0e hn (d1 := d1) (c := w') (m := p') hw'r hw'P (by omega) hp'
  have hp'w := par_lt _ 0 w' p' hp'
  have hw'ch : w' ∈ children (TRIO.gexp M r L d0 d1 (n - 1)) p' :=
    mem_children_iff.mpr ⟨by rw [hlP]; exact hw'P, hp'⟩
  have hchN := children_shift2 (d1 := d1) hlen hL0 hA hd0e hn (p := p' - r) (by omega)
  rw [show r + (p' - r) = p' by omega] at hchN
  have hwch : w' + L ∈ children (TRIO.gexp M r L d0 d1 n) (r + L + (p' - r)) := by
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
  have hnextP : ∀ e ∈ children (TRIO.gexp M r L d0 d1 (n - 1)) p', u' < e → w' ≤ e := by
    intro e he hue
    have := hnext (e + L) (List.mem_map.mpr ⟨e, he, rfl⟩) (by omega)
    omega
  -- the columns in `P`
  have hcu := col_copy2 hlen hL0 hA hd0e hn hd0p hd1p hgx (a := u' - r) (by omega)
  have hcw := col_copy2 hlen hL0 hA hd0e hn hd0p hd1p hgx (a := w' - r) (by omega)
  rw [show r + L + (u' - r) = u' + L by omega, show r + (u' - r) = u' by omega] at hcu
  rw [show r + L + (w' - r) = w' + L by omega, show r + (w' - r) = w' by omega] at hcw
  rw [hcu, hcw] at hcol
  simp only [Prod.mk.injEq] at hcol
  obtain ⟨hc0, hc1, hc2⟩ := hcol
  have hc0' : entry (TRIO.gexp M r L d0 d1 (n - 1)) 0 u' = entry (TRIO.gexp M r L d0 d1 (n - 1)) 0 w' := by
    omega
  obtain ⟨A, B, hsplit⟩ := consec_split (children_sorted _ p') hu'ch hw'ch hu'w'
    (fun e he hbet => by have := hnextP e he hbet.1; omega)
  have hle := hSDP p' A B u' w' hsplit
  rw [col_eq_entries, col_eq_entries] at hle
  unfold colLe at hle
  simp only at hle
  have hAu' : Anc0 (TRIO.gexp M r L d0 d1 (n - 1)) r u' := by
    have h := ancP_r hlen hL0 hA hd0e hn hd0p hd1p hgx (a := u' - r) (by omega)
    rwa [show r + (u' - r) = u' by omega] at h
  have hpu' := (mem_children_iff.mp hu'ch).2
  have hguard : TRIO.le1 (TRIO.gexp M r L d0 d1 (n - 1)) r u' ↔
      TRIO.le1 (TRIO.gexp M r L d0 d1 (n - 1)) r w' := by
    constructor
    · intro gu
      by_contra gw
      rw [if_pos gu, if_neg gw] at hc1
      omega
    · intro gw
      by_contra gu
      rw [if_neg gu, if_pos gw] at hc1
      apply gu
      have hwin := (le1_window (by rw [hlP]; exact hw'P) hAw').mp gw
      rw [le1_window (by rw [hlP]; exact hu'P) hAu']
      intro y hy1 hy2 hyr
      by_cases hyu : y = u'
      · have := hwin w' hAw' (Anc0.refl w') (by omega)
        rw [hyu]; omega
      · exact hwin y hy1 (Anc0.step hp' (anc0_par hy2 hyu hpu')) hyr
  have hc1' : entry (TRIO.gexp M r L d0 d1 (n - 1)) 1 u' = entry (TRIO.gexp M r L d0 d1 (n - 1)) 1 w' := by
    by_cases gu : TRIO.le1 (TRIO.gexp M r L d0 d1 (n - 1)) r u'
    · rw [if_pos gu, if_pos (hguard.mp gu)] at hc1; omega
    · rw [if_neg gu, if_neg (fun h => gu (hguard.mpr h))] at hc1; omega
  have hcolP : col (TRIO.gexp M r L d0 d1 (n - 1)) u' = col (TRIO.gexp M r L d0 d1 (n - 1)) w' := by
    rw [col_eq_entries, col_eq_entries, hc0', hc1', hc2]
  -- the comparison in `P` and the copy facts
  have hP := hWP p' u' w' hu'ch hw'ch hu'w' hnextP hcolP
  obtain ⟨_, hgu', hngu'⟩ := hF u' (by omega) (by rw [hlP]; exact hu'P)
  obtain ⟨_, hgw', hngw'⟩ := hF w' (by omega) (by rw [hlP]; exact hw'P)
  by_cases gu : TRIO.le1 (TRIO.gexp M r L d0 d1 (n - 1)) r u'
  · obtain ⟨hvu, hVu, _⟩ := hgu' gu
    obtain ⟨hvw, hVw, _⟩ := hgw' (hguard.mp gu)
    rw [hvu, hvw]
    rcases (le_iff _ _).mp hP with hlt | heq
    · exact le_of_lt (shf_lt_shf (hGP.ot_v r (by rw [hlP]; omega)) hV' (le_of_lt hVV)
        (hGP.ot_v w' (by rw [hlP]; exact hw'P)) (hGP.ot_v u' (by rw [hlP]; exact hu'P)) hVw hlt)
    · rw [heq]
  · rw [(hngu' gu).1, (hngw' (fun h => gu (hguard.mpr h))).1]
    exact hP


#print axioms copy_two


end LocalOrder

end Ytosk.Inverse.Regularity

