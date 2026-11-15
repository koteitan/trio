/-
**The sibling comparison of the copy pairs at `t = 2` (agent Sib, 2026-11-15).**

`N = M[n]`, `P = M[n − 1]`, `x = r + L`.  A pair `(u, w)` of `N` with `x < w` is the shift by `L` of a pair
`(u′, w′)` of `P` (`children_shift2`), with the same column in `P` and the same guard (`col_copy2`, `SibDec`,
`le1_window`).  The copy facts (`copy_facts_gexp`) give `v_N(i + L) = shf V V′ (v_P(i))` on guarded columns and
`v_N(i + L) = v_P(i)` on the others; `shf` is strictly monotone (`shf_lt_shf`).  So the comparison of `P` passes
to `N` (`sibCopy_t2_step`).  The comparison of `P` is the prefix case for `n = 2` and the induction hypothesis
for `n ≥ 3` (`sibColW_expand_t2`).  The copy root `x` has row 2 = 0 and is not the `w` of a pair with row 2
nonzero.
-/
import Ytosk.V3ASibCopy0

namespace Ytosk.ASib
open T Classical Ytosk.WfAbsW Ytosk.WfT2X WfExQ1 WfExQ2 WfT2X WfAbsW
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false

/-- **One step of the copies at `t = 2`**: the comparison of `P = M[n − 1]` gives that of the pairs of
`N = M[n]` with `x ≤ w` and row 2 of `w` nonzero. -/
theorem sibCopy_t2_step {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} {rkN : Bool → Nat → Nat} (IN : Inv3V3 (expand M n) σ rkN)
    {ρP : Valn} {rkP : Bool → Nat → Nat} (IP : Inv3V3 (expand M (n - 1)) ρP rkP)
    (hWP : SibColW (expand M (n - 1)) ρP) {p u w : Nat}
    (hu : u ∈ children (expand M n) p) (hw : w ∈ children (expand M n) p) (huw : u < w)
    (hnext : ∀ e ∈ children (expand M n) p, u < e → w ≤ e)
    (hcol : col (expand M n) u = col (expand M n) w) (he2w : entry (expand M n) 2 w ≠ 0)
    (hxw : M.length - 1 ≤ w) : σ.v w ≤ σ.v u := by
  have hM := C.std
  have hS := C.ne
  have IW : Inv3W M ρ rk := coreW C.S C.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  obtain ⟨r, hr⟩ := parLast_of hX.e00 hX.r01 hX.r12 hz
  rw [h2] at hr
  have hrx : r < M.length - 1 := par_lt M 2 _ r hr
  have hlen2 : 2 ≤ M.length := by omega
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  obtain ⟨L, hL⟩ : ∃ L, M.length - 1 = r + L := ⟨M.length - 1 - r, by omega⟩
  have hlen : r + L + 1 = M.length := by omega
  rw [hL] at hr
  have hexp : ∀ m, expand M m = TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m := by
    intro m
    have h := expand_eq_gexp M m hlen2 hzT (by rw [h2]; rw [hL]; exact hr)
    rw [h2, hL] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  have hL0 : 0 < L := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have he0lt := anc0_e0_lt hA (by omega)
  obtain ⟨he2r, h1lt⟩ := par2_facts hX.z2 (by omega) hr
  have hgx : TRIO.le1 M r (r + L) := by
    obtain ⟨_, _, _, _, hle, _⟩ := (par2_iff M (show r + L < M.length by omega)).mp hr
    exact hle
  have hCN := IN.cons
  have hCP := IP.cons
  have hGP := IP.good
  have hRP := IP.rank
  have hSDP : SibDec (expand M (n - 1)) := (sInvX_expand hX (n - 1)).loc.1
  have hBEP : BumpE2 (expand M (n - 1)) := (sInvX_expand hX (n - 1)).loc.2.2.1
  rw [hexp n] at hCN hu hw hnext hcol he2w
  rw [hexp (n - 1)] at hCP hGP hRP hWP hSDP hBEP
  generalize hd0 : entry M 0 (r + L) - entry M 0 r = d0 at *
  generalize hd1 : entry M 1 (r + L) - entry M 1 r = d1 at *
  have hd0e : entry M 0 (r + L) = entry M 0 r + d0 := by omega
  have hd0p : 0 < d0 := by omega
  have hd1p : 0 < d1 := by omega
  have hlN : (TRIO.gexp M r L d0 d1 n).length = r + n * L := TRIO.gexp_length hlen
  have hlP : (TRIO.gexp M r L d0 d1 (n - 1)).length = r + (n - 1) * L := TRIO.gexp_length hlen
  have hnL : n * L = (n - 1) * L + L := by rw [← Nat.succ_mul, show (n - 1).succ = n by omega]
  have hn1L : L ≤ (n - 1) * L := Nat.le_mul_of_pos_left L (by omega)
  -- the copy facts
  have hCR := t2CopyResV3 hM hS IW hz h2 r L hlen hr
  rw [hd0, hd1] at hCR
  obtain ⟨hKV, hB', hV', hVV⟩ := hCR n hn σ ρP hCN hCP hGP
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

/-- Row 2 of `w` is nonzero under the hypotheses of `SibColU3`. -/
theorem e2_ne_zero_of_not_counted {N : Mat} {p u w : Nat} (hcol : col N u = col N w)
    (hb : col N u ≠ bump N p) (hc : ¬ (Counted N p u ∧ Counted N p w)) : entry N 2 w ≠ 0 := by
  intro h0
  have he2 : entry N 2 u = entry N 2 w := congrArg (fun c : Nat × Nat × Nat => c.2.2) hcol
  have hcnt0 : ∀ i, entry N 2 i = 0 → col N i ≠ bump N p → Counted N p i := by
    intro i hi hnb
    refine ⟨hnb, ?_⟩
    rintro ⟨hU, _⟩
    unfold isUpg at hU
    rw [List.any_eq_true] at hU
    obtain ⟨j, _, hu⟩ := hU
    have hu' : upg N j = some i := by simpa using hu
    have := upg_target_e2 hu'
    omega
  exact hc ⟨hcnt0 u (by omega) hb, hcnt0 w h0 (by rw [← hcol]; exact hb)⟩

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

include hDI hF hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP in
/-- **The sibling comparison passes to every expansion at a step of type `t = 2`** (induction on `n`). -/
theorem sibColW_expand_t2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hW : SibColW M ρ) (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2) :
    ∀ n, 2 ≤ n → ∀ σ rkN, Inv3V3 (expand M n) σ rkN → SibColW (expand M n) σ := by
  have hD := hDropV3_of_inputs hDI
  have hpW := sibColW_prefix hD C.std C.ne C.I C.pre hW
  have hl : 2 ≤ M.length := by
    obtain ⟨r, hr⟩ := parLast_of C.S.e00 C.S.r01 C.S.r12 hz
    rw [h2] at hr
    have := par_lt M 2 _ r hr
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn σ rkN IN
    have hNstd : Std (expand M n) := Std.exp n C.std
    have hNS : expand M n ≠ SRO := ne_SRO_of_rk IN.rank
    have hX := (sInvXJ_std hNstd hNS).1
    -- the comparison of `P = M[n − 1]`
    have hPP : ∃ ρP rkP, Inv3V3 (expand M (n - 1)) ρP rkP ∧ SibColW (expand M (n - 1)) ρP := by
      by_cases hn3 : 3 ≤ n
      · obtain ⟨ρP, rkP, IP, _⟩ := expOutV3S_2 hF hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
          M ρ rk C hW hpW hz h2 (n - 1) (by omega)
        exact ⟨ρP, rkP, IP, ih (n - 1) (by omega) (by omega) ρP rkP IP⟩
      · have hn2 : n = 2 := by omega
        subst hn2
        refine ⟨drop1 M (M.length - 1) rk, rk, ?_, ?_⟩
        · rw [show 2 - 1 = 1 from rfl, expand_one]; exact C.pre (M.length - 1) (by omega) (by omega)
        · rw [show 2 - 1 = 1 from rfl, expand_one]; exact hpW (M.length - 1) (by omega) (by omega)
    obtain ⟨ρP, rkP, IP, hWP⟩ := hPP
    have hU4 : SibColU4 (expand M n) σ := by
      intro p u w hu hw huw hnext hcol hb hc hnon hA
      by_cases hwx : w < M.length - 1
      · exact sib_before_copies hD hF C hW (by omega) IN hu hw huw hnext hcol hwx
          (stepMonoV3_t2 hBXU2 M ρ rk C hz h2 n hn σ rkN IN w hwx)
      · exact sibCopy_t2_step C hz h2 hn IN IP hWP hu hw huw hnext hcol
          (e2_ne_zero_of_not_counted hcol hb hc) (by omega)
    exact sibColW_of_U hX IN.cons IN.good
      (sibColU_of_3 hNstd hNS IN.cons IN.rank IN.good (sibColU3_of_4 hNstd hNS IN.cons IN.good hU4))

/-- **`SibCopyU4` at the steps of type `t = 1`.** -/
def SibCopyU1 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → SibColW M ρ → col M (M.length - 1) ≠ (0, 0, 0) →
    TRIO.srow M (M.length - 1) = 1 → ∀ n, 2 ≤ n →
    ∀ σ rkN, Inv3V3 (expand M n) σ rkN → ∀ p u w, u ∈ children (expand M n) p →
      w ∈ children (expand M n) p → u < w → (∀ e ∈ children (expand M n) p, u < e → w ≤ e) →
      col (expand M n) u = col (expand M n) w → col (expand M n) u ≠ bump (expand M n) p →
      ¬ (Counted (expand M n) p u ∧ Counted (expand M n) p w) →
      (∃ j ∈ children (expand M n) w, col (expand M n) j = bump (expand M n) w ∧
        children (expand M n) j ≠ []) →
      ¬ (upg (expand M n) (w - 1) = some w ∧ topped (expand M n) u = true) →
      M.length - 1 ≤ w → σ.v w ≤ σ.v u

include hDI hF hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP in
/-- `SibCopyU12` from its part at `t = 1`; the part at `t = 2` is `sibColW_expand_t2`. -/
theorem sibCopyU12_of_1 (h1 : SibCopyU1) : SibCopyU12 := by
  intro M ρ rk C hW hz hs n hn σ rkN IN p u w hu hw huw hnext hcol hb hc hnon hA hxw
  have hs3 : TRIO.srow M (M.length - 1) = 0 ∨ TRIO.srow M (M.length - 1) = 1 ∨
      TRIO.srow M (M.length - 1) = 2 := by
    unfold TRIO.srow; split_ifs <;> simp
  rcases hs3 with h0 | h1' | h2
  · exact absurd h0 hs
  · exact h1 M ρ rk C hW hz h1' n hn σ rkN IN p u w hu hw huw hnext hcol hb hc hnon hA hxw
  · exact sibColW_expand_t2 hDI hF hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP C hW hz h2
      n hn σ rkN IN p u w hu hw huw hnext hcol

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP in
/-- **`HSibColV3` from the other order residuals and the two statements at the steps of type `t = 1`**:
step monotonicity at the pairs before the copies, and the copy pairs. -/
theorem hSibColV3_of_route5 (hMono1 : StepMonoSib1) (hCopy1 : SibCopyU1) : HSibColV3 :=
  hSibColV3_of_route4 hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    hMono1 (sibCopyU12_of_1 hDI hF hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP hCopy1)

end

#print axioms sibCopy_t2_step
#print axioms sibColW_expand_t2
#print axioms hSibColV3_of_route5

end Ytosk.ASib
