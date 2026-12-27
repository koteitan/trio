import Inverse.VaultOrderSecondCopy

/-! # The same shift acts on both high siblings of a row-two copy -/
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

-- Adapted from ASib.sibCopy_t2_step with the copy hypotheses from Case and take_sub.
open WfAbsW WfT2X WfExQ1 WfExQ2 V3Main
include good in
theorem copy_two {u w : Nat} (H : ThirdRow.Case M r L) (hn : 2 ≤ n)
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
  have hWP := whole good hP ht
  have hp := H.parent hn
  have hsize := (H.cut hn).size
  rw [H.step hd0e hd1e n,H.step hd0e hd1e (n-1)] at *
  obtain ⟨hu,hw,huw,hnext,hcol,_,he⟩ := ha
  have he2w := ne_of_eq_of_ne he (by decide : (1:Nat) ≠ 0)
  have hCN := consistent hN.1 hN.2
  have hCP := consistent hP.1 hP.2
  have hGP := good _ hP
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
  have hV' := (good _ hN).ot_v _ hsize
  have hle := take_sub good hN (by omega : r < r+(n-1)*L) (by rw [hlN];omega)
  rw [gexp_take_prev hlen hL0 (by omega)] at hle
  have hVV := hle.trans_lt (v_par1_lt hCN (good _ hN) hRN _ _ _ le_rfl hsize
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

end Ytosk.Inverse.OrderProof

