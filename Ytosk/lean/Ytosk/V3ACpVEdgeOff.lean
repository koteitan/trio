/-
**t = 2: at a copy frame `v_P(r) = v_M(r)`, so the residual `KAEdgeOff` holds (agent CpV, 2026-11-15).**

`KAEdgeOff M ρ V V′ u` asks the root edge at the copy frames with `V = v_P(r) ≠ v_M(r)` (`P = M[n − 1]`).
There is no such frame:
- `n ≥ 3`: `v_P(r) = v_M(r)` (`vr_N`, V3ExpT2X).
- `n = 2`, `r + 1 < x`: `P = M.take x` and `v_P(r) = v_M(r)` (`vr_take_eq`: the proof of `vr_take_le` with
  equality; `r` keeps its upgrade because `r + 1` is still a column of `M.take x`).
- `n = 2`, `r + 1 = x`: `P = M.take x` has length `r + 1`, so a copy frame `(i, c)` with `r ≤ i < c` does not exist.
-/
import Ytosk.V3ACpVEdgeM

namespace Ytosk.ACpV

open T Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **`v(r)` of `M[1] = M.take x` is that of `M`** when `r + 1 < x`. -/
theorem vr_take_eq {M : Mat} {r L d0 d1 : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hA : Anc0 M r (r + L)) (hd0e : entry M 0 (r + L) = entry M 0 r + d0) (he2r : entry M 2 r = 0)
    (hUM : UAT M) (hUG : UAT (TRIO.gexp M r L d0 d1 1)) {ρ τ : Valn} {rkM rkG : Bool → Nat → Nat}
    (hCM : Cons M ρ) (hGM : Good3 M ρ) (hRM : Rk M rkM) (hCG : Cons (TRIO.gexp M r L d0 d1 1) τ)
    (hRG : Rk (TRIO.gexp M r L d0 d1 1) rkG) (hr1x : r + 1 < r + L) : τ.v r = ρ.v r := by
  set G := TRIO.gexp M r L d0 d1 1 with hG
  have hlG : G.length = r + 1 * L := TRIO.gexp_length hlen
  have hag := agree_gexp hlen hL hA hd0e (le_refl 1) he2r hUM hUG hCM hCG hRG
  have hrM : r < M.length := by omega
  have hr1M : Anc0 M r (r + 1) := anc_between hA (r + 1) (by omega) (by omega)
  have hnd : ∀ m, entry M 1 r ≠ 0 → (par M 1 r = some m ∨ (entry M 2 r = 0 ∧ upg M r = some m)) →
      ¬ DepS M (SR r) false m := by
    intro m h1 hm hd
    rcases hm with hm | ⟨h2, hm⟩
    · exact not_depS_v_self hRM hrM (DepS.vpar h1 hm hd)
    · exact not_depS_v_self hRM hrM (DepS.vupg h1 h2 hm hd)
  rw [(hCG r (by omega)).2, (hCM r hrM).2]
  unfold vRhs
  rw [entry_gexp_pre hlen (le_refl 1) 1 (by omega), entry_gexp_pre hlen (le_refl 1) 2 (by omega),
    par_gexp_pre hlen (le_refl 1) 1 (by omega)]
  by_cases h1 : entry M 1 r = 0
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1, if_pos he2r, if_pos he2r]
  have hV : vOpt τ (par M 1 r) = vOpt ρ (par M 1 r) := by
    cases hm : par M 1 r with
    | none => rfl
    | some m =>
      show τ.v m = ρ.v m
      exact (hag m (par_lt M 1 r m hm)).2 (hnd m h1 (Or.inl hm))
  rw [hV]
  have hu : upg G r = upg M r := by
    rw [← upg_take G hr1x, hG, gexp_take_x hlen (le_refl 1), upg_take M hr1x]
  rw [hu]
  cases hk : upg M r with
  | none => rfl
  | some k =>
    simp only
    have hkr := upg_lt_of_child hr1M hk
    rw [(hag k hkr).2 (hnd k h1 (Or.inr ⟨he2r, hk⟩))]

/-- **At a copy frame `v_P(r) = v_M(r)`** (`P = M[n − 1]`; a copy frame is a column `i ≥ r` of `P` with a counted
child). -/
theorem vP_eq_ctx {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : V3Main.StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L n : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r) (hn : 2 ≤ n)
    {ρP : Valn} (hCP : Cons (G2 M r L (n - 1)) ρP)
    {i c : Nat} {Lc R : List Nat} (hri : r ≤ i) (hCL : CL (G2 M r L (n - 1)) i = Lc ++ c :: R) :
    ρP.v r = ρ.v r := by
  have hM := C.std
  have hS := C.ne
  have I := V3Main.coreW C.S C.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  have hrx : r < r + L := par_lt M 2 _ r hr
  have hL : 0 < L := by omega
  have hlen2 : 2 ≤ M.length := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have he0lt := anc0_e0_lt hA (by omega)
  obtain ⟨he2r, h1lt⟩ := par2_facts hX.z2 (by omega) hr
  have hd0e : entry M 0 (r + L) = entry M 0 r + (entry M 0 (r + L) - entry M 0 r) := by omega
  have hd1e : entry M 1 (r + L) = entry M 1 r + (entry M 1 (r + L) - entry M 1 r) := by omega
  have hexp : ∀ m, expand M m = TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m := by
    intro m
    have h := expand_eq_gexp M m hlen2 hzT (by rw [h2, show M.length - 1 = r + L by omega]; exact hr)
    rw [h2, show M.length - 1 = r + L by omega] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  have hrq : Anc0 M r q := anc0_par hA (by omega) hq
  have hqs : q ≠ r → col M (r + L) = bump M q ∧ ∀ i, par M 0 q = some i → col M q ≠ bump M i := by
    intro hqr
    have hqr' : r ≤ q := hrq.le
    obtain ⟨pq, hpq⟩ := par0_of_anc hrq (Ne.symm hqr)
    have hq' : par M 0 (r + L) = some (r + (q - r)) := by rw [show r + (q - r) = q by omega]; exact hq
    have hpq' : par M 0 (r + (q - r)) = some pq := by rw [show r + (q - r) = q by omega]; exact hpq
    obtain ⟨Txb, Tqb, _⟩ := t2_qn_struct hX hJ hlen hr hq' (by omega) hpq'
    rw [show r + (q - r) = q by omega] at Txb Tqb
    refine ⟨Txb, fun i hi => ?_⟩
    rw [hpq] at hi; cases hi; exact Tqb
  have hqb : ∀ i, par M 0 q = some i → col M q ≠ bump M i := by
    intro i hi
    by_cases hqr : q = r
    · intro h
      rw [hqr] at h
      have := e2_of_col (show col M r = (entry M 0 i + 1, entry M 1 i, 1) from h); omega
    · exact (hqs hqr).2 i hi
  have hr1 : par M 1 (r + L) = some r := par1_x_r (by omega) hX.z2 hX.loc.2.1 hr
  have hUM : UAT M := hX.toSInv.uat
  have hUG : ∀ m, UAT (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) := fun m => by
    rw [← hexp m]; exact (sInvX_expand hX m).toSInv.uat
  have hRk : ∀ m, 1 ≤ m → ∃ rk', Rk (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) rk' := fun m hm => by
    obtain ⟨rk', h'⟩ := rk_expand_t2 hX hJ hz h2 I.rank m hm
    rw [hexp m] at h'; exact ⟨rk', h'⟩
  obtain ⟨rkP, hRP⟩ := hRk (n - 1) (by omega)
  have hlP : (G2 M r L (n - 1)).length = r + (n - 1) * L := TRIO.gexp_length hlen
  have hc := mem_children (cl_mem_children (show c ∈ CL (G2 M r L (n - 1)) i by rw [hCL]; simp))
  by_cases hn1 : n - 1 = 1
  · rw [hn1, Nat.one_mul] at hlP
    by_cases hr1x : r + 1 < r + L
    · have hCP' : Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
          (entry M 1 (r + L) - entry M 1 r) 1) ρP := by
        have h := hCP; rw [hn1] at h; exact h
      have hRP' : Rk (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
          (entry M 1 (r + L) - entry M 1 r) 1) rkP := by
        have h := hRP; rw [hn1] at h; exact h
      exact vr_take_eq hlen hL hA hd0e he2r hUM (hUG 1) I.cons I.good I.rank hCP' hRP' hr1x
    · exfalso
      have h1 := hc.1
      have h2' := hc.2
      rw [hn1] at h2'
      rw [hlP] at h2'
      omega
  · exact vr_N hlen hL hA hq hd0e (by omega) hd1e he2r h1lt hqb hr1 hUM (hUG (n - 1)) I.cons hCP hRP

/-- **The residual `KAEdgeOff` holds**: at every copy frame `v_P(r) = v_M(r)`. -/
theorem t2VRAK_KAEdgeOff :
    V3Main.T2AtV3 (fun M ρ => T2VRAK (fun V V' _ _ _ u => KAEdgeOff M ρ V V' u) M) := by
  intro M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV hne
  exact absurd (vP_eq_ctx C hz h2 hlen hr hn hCP hri hCL) (hne r L hlen hr)

/-- **The hypothesis `hAGP` of `translation_order_res30`** from `RootEdgeM` and `KG3`. -/
theorem t2VRAK_KAG2P_of_M3
    (hRM : V3Main.T2AtV3 (fun M ρ => RootEdgeM M ρ))
    (hG : V3Main.T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => KG3 V a Lv cv u) M)) :
    V3Main.T2AtV3 (fun M _ => T2VRAK V3Main.SeedPF.KAG2P M) :=
  t2VRAK_KAG2P_of_M hRM t2VRAK_KAEdgeOff hG

/-- **The hypothesis `hAGP` of `translation_order_res30`** from `RootEdgeMU` at the levels of the copy frames and
`KG3`. -/
theorem t2VRAK_KAG2P_of_MU3
    (hRM : V3Main.T2AtV3 (fun M ρ => T2VRAK (fun _ _ _ _ _ u => RootEdgeMU M ρ u) M))
    (hG : V3Main.T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => KG3 V a Lv cv u) M)) :
    V3Main.T2AtV3 (fun M _ => T2VRAK V3Main.SeedPF.KAG2P M) :=
  t2VRAK_KAG2P_of_edge3 (t2VRAK_KAEdge_of_MU hRM t2VRAK_KAEdgeOff) hG

#print axioms vr_take_eq
#print axioms vP_eq_ctx
#print axioms t2VRAK_KAEdgeOff
#print axioms t2VRAK_KAG2P_of_M3
#print axioms t2VRAK_KAG2P_of_MU3

end Ytosk.ACpV
