/-
**t2-below, the group of `q` (2026-11-15).**

The third group of `T2BelowResXU2` (`q = P_0(x) ≠ r`): `o_N(q)` is in standard form and the values of the counted
children of `q` in `N = M[n]` do not increase.  Proved without any open lemma:
`CL_N(q) = [x]` (`C_qframe`), `v_N(x) = v_N(r) + last(v_N(q)) = v_N(q)` (`vr_N`, `vq_eq_gexp`, `qnS_vxs`), so
`o_N(q) = ψ_s(step s 0 s y)` with `o_N(x) = ψ_s(y)`, `s = v_N(q)`; this is standard by `step_ot_of_le'`.
-/
import Ytosk.V3KAG2Prefix
import Ytosk.V3StepOT

namespace Ytosk.ABlw
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The structural context of a step of type `t = 2` in `N = M[n]`: a ranking of `N` and `v_N(r) = v_M(r)`. -/
theorem ctxN {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    {n : Nat} (hn : 2 ≤ n) {σ : Valn}
    (hCN : Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ) :
    (∃ rkN, Rk (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) rkN) ∧
      σ.v r = ρ.v r := by
  have I : Inv3W M ρ rk := coreW C.S C.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std C.std C.ne
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hL0 : 0 < L := by omega
  have hlen2 : 2 ≤ M.length := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have hd0e : entry M 0 (r + L) = entry M 0 r + (entry M 0 (r + L) - entry M 0 r) := by
    have := anc0_e0_lt hA (by omega); omega
  obtain ⟨he2r, h1lt⟩ := par2_facts I.z2 (show r + L < M.length by omega) hr
  have hd1e : entry M 1 (r + L) = entry M 1 r + (entry M 1 (r + L) - entry M 1 r) := by omega
  have hr1 : par M 1 (r + L) = some r := par1_x_r (by omega) I.z2 I.z1 hr
  obtain ⟨q, hq⟩ : ∃ q, par M 0 (r + L) = some q := by
    have := anc0_par_exists hA (by omega); obtain ⟨q, hq, _⟩ := this; exact ⟨q, hq⟩
  have hqb : ∀ i, par M 0 q = some i → col M q ≠ bump M i := by
    intro i hi hb
    by_cases hqr : q = r
    · subst hqr
      have := e2_of_col (show col M q = (entry M 0 i + 1, entry M 1 i, 1) from hb); omega
    · rw [par0_q_t2 C.std C.ne I hlen hr hq hqr] at hi; cases hi
      obtain ⟨Txb, Tqb, _, _, _⟩ := t2_qn_struct hX hJ hlen hr (show par M 0 (r + L) = some (r + (q - r)) by
        rw [show r + (q - r) = q by have := (par_lt M 0 q r (par0_q_t2 C.std C.ne I hlen hr hq hqr)); omega]; exact hq)
        (by have := par_lt M 0 _ _ hq; have := par_lt M 0 q r (par0_q_t2 C.std C.ne I hlen hr hq hqr); omega)
        (by rw [show r + (q - r) = q by have := (par_lt M 0 q r (par0_q_t2 C.std C.ne I hlen hr hq hqr)); omega]
            exact par0_q_t2 C.std C.ne I hlen hr hq hqr)
      rw [show r + (q - r) = q by have := (par_lt M 0 q r (par0_q_t2 C.std C.ne I hlen hr hq hqr)); omega] at Tqb
      exact Tqb hb
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  have hexp : ∀ m, expand M m = TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m := by
    intro m
    have h := expand_eq_gexp M m hlen2 hzT (by rw [h2, show M.length - 1 = r + L by omega]; exact hr)
    rw [h2, show M.length - 1 = r + L by omega] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  have hUN : UAT (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) := by
    rw [← hexp n]; exact (sInvX_expand hX n).toSInv.uat
  obtain ⟨rkN, hRN⟩ := rk_expand_t2 hX hJ hz h2 I.rank n (by omega)
  rw [hexp n] at hRN
  exact ⟨⟨rkN, hRN⟩, vr_N hlen hL0 hA hq hd0e hn hd1e he2r h1lt hqb hr1 I.uat hUN I.cons hCN hRN⟩

/-- `comps a a = []` for a standard `a`. -/
theorem comps_self_nil {a : T} (ha : isOT a = true) : comps a a = [] :=
  comps_eq_nil_of_lev (fun q hq => lev_lt_of_summand ha hq)

/-- **A single counted child with the index of its parent keeps the parent standard.** -/
theorem ot_single_same {a y : T} (ha : isOT a = true) (hc : isOT (psi a y z) = true) :
    isOT (psi a (step a z a y z) z) = true := by
  have hBot : isOT (psi a z z) = true := isOT_psi_zz ha
  refine step_ot_of_le' hBot hc (fun q hq => by simp [summands] at hq)
    (fun g hg => by rw [comps_self_nil ha] at hg; simp at hg) (fun hsa g hg => ?_)
  have hgy : g < y := by
    have h := (isOT_psi_iff.mp hc).2.2.2.2
    exact h g hg
  exact le_trans (le_of_lt hgy) (y_le_step hc (fun q hq => by simp [summands] at hq) hsa)

/-- **The group of `q`** of `T2BelowResXU2`. -/
theorem q_group {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    {n : Nat} (hn : 2 ≤ n) {σ : Valn}
    (hCN : Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ)
    (hOT : ∀ b j, r + L ≤ j → j < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n).length → isOT (valB σ b j) = true) :
    ∀ q, par M 0 (r + L) = some q → q ≠ r → isOT (σ.o q) = true ∧
      (cvals (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ q).Pairwise
        (fun a b => b ≤ a) := by
  intro q hq hqr
  have I : Inv3W M ρ rk := coreW C.S C.I
  obtain ⟨⟨rkN, hRN⟩, hvr⟩ := ctxN C hz h2 hlen hr hn hCN
  obtain ⟨hCLq, hvx⟩ := C_qframe C.std C.ne I hz h2 hlen hr hq hqr hn hCN hRN hvr
  have hvq : σ.v q = qnS M ρ r L q := vq_eq_gexp C.std C.ne I hz h2 hlen hr hn hCN hq hqr
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hlN := TRIO.gexp_length (M := M) (j0 := r) (Lb := L) (d0 := entry M 0 (r + L) - entry M 0 r)
    (d1 := entry M 1 (r + L) - entry M 1 r) (n := n) hlen
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  have hxN : r + L < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n).length := by rw [hlN]; omega
  have hqN : q < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n).length := by omega
  have hs'ot : isOT (qnS M ρ r L q) = true := qnS_ot I (by omega) L q
  have hoxot : isOT (σ.o (r + L)) = true := hOT true (r + L) (le_refl _) hxN
  have hvxot : isOT (σ.v (r + L)) = true := hOT false (r + L) (le_refl _) hxN
  have hcv : cvals (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ q =
      [σ.o (r + L)] := by rw [cvals_eq_mapC hCN, hCLq]; rfl
  have hdec : (cvals (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n) σ q).Pairwise (fun a b => b ≤ a) := by
    rw [hcv]; exact List.pairwise_singleton _ _
  refine ⟨?_, hdec⟩
  -- the contributions of the children of `q` are `0` or the single summand `o_N(x)`
  have hs : ∀ t ∈ (children (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n) q).map (cnt (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n) σ q), t = z ∨ Single t := by
    intro t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    rw [cnt_eq_ite]
    by_cases hcc : Counted (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) n) q c
    · rw [if_pos hcc]
      have hcCL : c ∈ CL (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
          (entry M 1 (r + L) - entry M 1 r) n) q := by
        unfold CL; rw [List.mem_filter]; exact ⟨hc, by simpa using hcc⟩
      rw [hCLq] at hcCL
      have hcx : c = r + L := by simpa using hcCL
      subst hcx
      exact Or.inr ⟨hoxot, o_psi_form hCN hxN⟩
    · rw [if_neg hcc]; exact Or.inl rfl
  have hvqot : isOT (σ.v q) = true := by rw [hvq]; exact hs'ot
  have ho := o_spArg_loc hCN hqN hvqot hs hdec
  obtain ⟨y0, hy0⟩ := o_psi_sub hCN hxN
  rw [sf_ot hvxot, hvx, hvq, qnS_vxs] at hy0
  rw [ho, hcv, sumN_single hoxot, hy0, hvq, spArg_single]
  exact ot_single_same hs'ot (by rw [← hy0]; exact hoxot)

end Ytosk.ABlw

#print axioms Ytosk.ABlw.q_group
