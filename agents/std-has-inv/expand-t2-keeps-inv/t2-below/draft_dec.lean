/-
**t2-below, the seed part: the decrease of the counted children of `r` in `N = M[n]` outside the case C (2026-11-15).**

In the cases qr, qn, sv the last counted child of `r` in `N` is a new column whose subscript is below the subscripts
of the children before it, so `cvals N σ r` does not increase.  No open lemma is used.
- qr (`q = r`, nothing upgrades to `x`): `CL_N(r) = Lc ++ [x]`, the children in `Lc` keep their `o` (`data_qr`),
  `v_N(x) = V + 1 < V + ω = v_M(x)` (`vx_eq`, `v_x_qr`), so `o_N(x) < o_M(x)`.
- qn (`q ≠ r` last counted child): `CL_N(r) = Lc ++ [q]` (`data_qn`), `v_N(q) = qnS < v_M(q)` (`vq_eq_gexp`, `qn_vqlt`).
- sv (`x − 1` upgrades to `x`): `CL_N(r) = CL_T(r) ++ [x]` with the values of `T = M.take x` (`data_sv`), and every
  child `d` of `r` in `T` has `V + 1 < v_T(d)` (`sv_children_ctxV3`).
`T2BelowSeedAtC` asks the decrease only in the case C; `t2Below_of_seedC_abs` is the entry with this residual.
-/
import Ytosk.V3ABlwSplit

namespace Ytosk.ABlw
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- `v_N(x) = V + 1` when `q = r`. -/
theorem vx_qr {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some r)
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} {rkN : Bool → Nat → Nat}
    (hCN : Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ)
    (hRN : Rk (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) rkN) :
    σ.v (r + L) = succ (ρ.v r) := by
  have I : Inv3W M ρ rk := coreW C.S C.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std C.std C.ne
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hL0 : 0 < L := by omega
  have hlen2 : 2 ≤ M.length := by omega
  have hrM : r < M.length := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have hd0e : entry M 0 (r + L) = entry M 0 r + (entry M 0 (r + L) - entry M 0 r) := by
    have := anc0_e0_lt hA (by omega); omega
  obtain ⟨he2r, h1lt⟩ := par2_facts I.z2 (show r + L < M.length by omega) hr
  have hd1e : entry M 1 (r + L) = entry M 1 r + (entry M 1 (r + L) - entry M 1 r) := by omega
  have hr1 : par M 1 (r + L) = some r := par1_x_r (by omega) I.z2 I.z1 hr
  have hrb : ∀ p, par M 0 r = some p → col M r ≠ bump M p := fun p _ h => by
    have := e2_of_col (show col M r = (entry M 0 p + 1, entry M 1 p, 1) from h); omega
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
  rcases vx_eq hlen hL0 hA hq hd0e hn hd1e he2r h1lt hrb hr1 (fun h => absurd rfl h) I.be hJ hX.r0p I.uat hUN
    I.cons I.good hCN hRN with h | ⟨h, _⟩
  · rw [h, add_one_eq_succ (I.good.ot_v r hrM)]
  · exact absurd rfl h

/-- **The decrease of the counted children of `r` in `N`**, cases qr, qn, sv. -/
theorem seed_dec_notC {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    {n : Nat} (hn : 2 ≤ n) {σ : Valn}
    (hCN : Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ)
    (hOT : ∀ b j, r + L ≤ j → j < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n).length → isOT (valB σ b j) = true)
    (hnc : ¬ T2CCase M r L) :
    (cvals (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ r).Pairwise
      (fun a b => b ≤ a) := by
  have I : Inv3W M ρ rk := coreW C.S C.I
  obtain ⟨⟨rkN, hRN⟩, hvr⟩ := ctxN C hz h2 hlen hr hn hCN
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  have hxM : r + L < M.length := by omega
  have hlN := TRIO.gexp_length (M := M) (j0 := r) (Lb := L) (d0 := entry M 0 (r + L) - entry M 0 r)
    (d1 := entry M 1 (r + L) - entry M 1 r) (n := n) hlen
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  have hxN : r + L < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n).length := by rw [hlN]; omega
  obtain ⟨he2r, h1lt⟩ := par2_facts I.z2 hxM hr
  have hvxot : isOT (σ.v (r + L)) = true := hOT false (r + L) (le_refl _) hxN
  rw [cvals_eq_mapC hCN]
  rcases t2_seed_cases hlen hr with hc | hc | hc | hc
  · -- qr
    obtain ⟨hq, hXu⟩ := hc
    have hxb : col M (r + L) ≠ bump M r := fun h => by
      have := e1_of_col (show col M (r + L) = (entry M 0 r + 1, entry M 1 r, 1) from h); omega
    obtain ⟨Lc, hCLM⟩ := cl_r_split hlen hq hXu hxb
    obtain ⟨hCLN, _, hLc⟩ := SeedFO.data_qr C.std C.ne I hz h2 hlen hr hq hXu hCLM hn hCN hRN
    have hvx := vx_qr C hz h2 hlen hr hq hn hCN hRN
    have hlt : σ.o (r + L) < ρ.o (r + L) := by
      obtain ⟨y, hy⟩ := o_psi_sub hCN hxN
      obtain ⟨y', hy'⟩ := o_psi_sub I.cons hxM
      rw [hy, hy', sf_ot hvxot, sf_ot (I.good.ot_v _ hxM), psi_lt_psi_z_iff]
      left
      rw [hvx, v_x_qr I hlen hr]
      exact app_natT_lt_add_w _ 1
    have hpM := I.good.dec r hrM
    rw [cvals_eq_mapC I.cons, hCLM] at hpM
    rw [hCLN]
    simp only [List.map_append, List.map_cons, List.map_nil] at hpM ⊢
    rw [List.map_congr_left hLc]
    have hp1 := List.pairwise_append.mp hpM
    refine List.pairwise_append.mpr ⟨hp1.1, by simp, fun t ht b hb => ?_⟩
    simp at hb; rw [hb]
    exact le_trans (le_of_lt hlt) (hp1.2.2 t ht (ρ.o (r + L)) (by simp))
  · -- qn
    obtain ⟨q, Lc, hq, hqr, hCLM⟩ := hc
    have hqx : q < r + L := par_lt M 0 _ _ hq
    have hqM : q < M.length := by omega
    have hqN : q < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) n).length := by omega
    obtain ⟨hCLN, _, _, hLc⟩ := SeedFO.data_qn C.std C.ne I hz h2 hlen hr hq hqr hCLM hn hCN hRN
    have hvq : σ.v q = qnS M ρ r L q := vq_eq_gexp C.std C.ne I hz h2 hlen hr hn hCN hq hqr
    have hlt : σ.o q < ρ.o q := by
      obtain ⟨y, hy⟩ := o_psi_sub hCN hqN
      obtain ⟨y', hy'⟩ := o_psi_sub I.cons hqM
      rw [hy, hy', hvq, sf_ot (qnS_ot I hrM L q), sf_ot (I.good.ot_v _ hqM), psi_lt_psi_z_iff]
      left
      exact qn_vqlt C.std C.ne I hlen hr hq hqr
    have hpM := I.good.dec r hrM
    rw [cvals_eq_mapC I.cons, hCLM] at hpM
    rw [hCLN]
    simp only [List.map_append, List.map_cons, List.map_nil] at hpM ⊢
    rw [List.map_congr_left hLc]
    have hp1 := List.pairwise_append.mp hpM
    refine List.pairwise_append.mpr ⟨hp1.1, by simp, fun t ht b hb => ?_⟩
    simp at hb; rw [hb]
    exact le_trans (le_of_lt hlt) (hp1.2.2 t ht (ρ.o q) (by simp))
  · -- sv
    obtain ⟨hq, hux⟩ := hc
    have htP := topP_sv hlen I.z2 I.z1 hr hq hux
    have J := C.pre (r + L) (by omega) (by omega)
    obtain ⟨hCLN, _, hLc⟩ := SeedFO.data_sv C.std C.ne I hz h2 hlen hr hq hux htP hn hCN hRN J.cons J.good J.rank
    obtain ⟨_, _, hch⟩ := sv_children_ctxV3 C.std C.ne I C hlen hr hq hux J.cons
    have hvx := vx_qr C hz h2 hlen hr hq hn hCN hRN
    have hrT : r < (M.take (r + L)).length := by rw [List.length_take]; omega
    have hpT := J.good.dec r hrT
    rw [cvals_eq_mapC J.cons] at hpT
    rw [hCLN]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [List.map_congr_left hLc]
    refine List.pairwise_append.mpr ⟨hpT, by simp, fun t ht b hb => ?_⟩
    simp at hb; rw [hb]
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    have hdc := cl_mem_children hd
    have hdT := (mem_children hdc).2
    obtain ⟨y, hy⟩ := o_psi_sub hCN hxN
    obtain ⟨y', hy'⟩ := o_psi_sub J.cons hdT
    apply le_of_lt
    rw [hy, hy', sf_ot hvxot, sf_ot (J.good.ot_v _ hdT), psi_lt_psi_z_iff]
    left
    rw [hvx]
    exact hch d hdc
  · exact absurd hc hnc

/-- The seed facts with the decrease asked only in the case C. -/
def SeedFactsC (M N : Mat) (ρ σ : Valn) (r L : Nat) : Prop :=
  ((∀ U : T → Prop, (∀ u, U u → PathLvA M ρ r u) → RClaimU U ρ σ r) ∧
    (∀ X X', ρ.o r = psi (ρ.v r) X z → σ.o r = psi (ρ.v r) X' z → X' ≠ X → REr X X')) ∧
  (Lhd z (σ.o r) (ρ.o r) ∧ isOT (σ.o r) = true ∧
    (T2CCase M r L → (cvals N σ r).Pairwise (fun a b => b ≤ a)))

/-- **Residual (seed part, narrowed)**: `T2BelowSeedAt` with the decrease only in the case C. -/
def T2BelowSeedAtC (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ∀ n, 2 ≤ n →
    (∀ m, 1 ≤ m → m < n → ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ → Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ) →
    ∀ σ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ →
    (∀ b j, r + L ≤ j → j < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n).length → isOT (valB σ b j) = true) →
    σ.v r = ρ.v r →
    SeedFactsC M (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) ρ σ r L

theorem t2BelowSeedAt_of_C {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (h : T2BelowSeedAtC M ρ) : T2BelowSeedAt M ρ := by
  intro r L hlen hr n hn hlow σ hCN hOT hvr
  obtain ⟨h1, hL, hO, hD⟩ := h r L hlen hr n hn hlow σ hCN hOT hvr
  refine ⟨h1, hL, hO, ?_⟩
  by_cases hc : T2CCase M r L
  · exact hD hc
  · exact seed_dec_notC C hz h2 hlen hr hn hCN hOT hc

/-- **The input `hBXU2` of `translation_order_res30`** from the narrowed seed part and the absorption part. -/
theorem t2Below_of_seedC_abs (hS : T2AtV3 (fun M ρ => T2BelowSeedAtC M ρ))
    (hA : T2AtV3 (fun M ρ => T2BelowAbsAt M ρ)) : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ) :=
  t2Below_of_seed_abs (fun M ρ rk C hz h2 => t2BelowSeedAt_of_C C hz h2 (hS M ρ rk C hz h2)) hA

end Ytosk.ABlw

#print axioms Ytosk.ABlw.seed_dec_notC
#print axioms Ytosk.ABlw.t2Below_of_seedC_abs
