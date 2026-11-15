/-
**lb-t2-bump: the base call `(o, r)` in the sub-class qn (2026-11-15, agent LbB).**

Class bump (`x` is the bump child of `q = P_0(x)`) is the case `q ≠ r` of the `t = 2` seed analysis, and then
`P_0(q) = r`. Sub-class qn: `q` is the last counted child of `r` (`CL M r = Lc ++ [q]`).

- Old value: `o_M(r) = ψ_V(B + Ω_s)`, `s = v_M(q) = V + ω^{S+1}` (`leaf_M_side`, `qn_take_t1LV3`).
- New value: `o_{M[n]}(r) = ψ_V(B + Ω_{t_{n−1}})`, `t_0 = t_1`, `t_{j+1} = shf V s′ (t_j)`, `s′ = V + ω^S`
  (`seed_r_value_qnV3`).
- `base_qn` : `fsD(o_M(r), k) < o_{M[k+2]}(r)`, strictly (so it serves `k = 0`), and `o_M(r) = ψ_V(X)` with
  `X ≠ 0` not a successor. The term part is `fsD_lt_tqN` (V3ALbBTerm).

The lower bound does not hold at `(v, q)` and `(o, q)` for `k ≥ 2`: `v_{M[n]}(q) = s′` for every `n`, and
`fsD(s, k) = V + ω^S·k`. The upper bound `o_N(r) ≤ o_M(r)` is the seed field of `T2BelowAtV3U2`.
-/
import Ytosk.V3ALbBTerm

namespace Ytosk.ALbB
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem app_om_ne_z (B s : T) : app B (psi s z z) ≠ z := by
  intro h0
  have := WfQrL12.last_app_single (s := s) (y := z) B
  rw [h0] at this; simp [last] at this

theorem isSucc_app_om (B : T) {s : T} (hsz : s ≠ z) : isSucc (app B (psi s z z)) = false := by
  unfold isSucc
  rw [WfQrL12.last_app_single]
  have : (psi s z z == one) = false := by
    rw [beq_eq_false_iff_ne]
    intro h1; unfold one at h1
    exact hsz (T.psi.inj h1).1
  exact this

theorem add_psi_ne_z (V a b c : T) : add V (psi a b c) ≠ z := by
  obtain ⟨P, hP, _⟩ := add_eq_app_prefix V (psi a b c)
  rw [hP]
  cases P <;> simp

/-- `V + ω^{S+1}` is not a successor. -/
theorem isSucc_add_omega_succ {S : T} (hS : isOT S = true) (V : T) :
    isSucc (add V (omega (app S one))) = false := by
  obtain ⟨s, b, _, h2⟩ := omega_succ_form hS
  rw [h2]
  obtain ⟨P, hP, _⟩ := add_eq_app_prefix V (psi s (app b one) z)
  rw [hP, isSucc_app P (by simp)]
  apply isSucc_psi_nz
  intro h1; unfold one at h1
  obtain ⟨-, h3, -⟩ := T.psi.inj h1
  cases b <;> simp at h3

/-- **The base of the sub-class qn** (`q ≠ r`, `q` the last counted child of `r`):
`fsD(o_M(r), k) < o_{M[k+2]}(r)`, and the form of `o_M(r)`. `hGood`: the expansions `M[m]`, `m ≥ 1`, have
`Good3`. -/
theorem base_qn {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
    {Lc : List Nat} (hCLM : CL M r = Lc ++ [q]) (hRes : QNRel M ρ r L q Lc)
    (hGood : ∀ m, 1 ≤ m → ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) m) τ → Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) m) τ)
    {k : Nat} {σ : Valn}
    (hCN : Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) (k + 2)) σ) :
    fsD (ρ.o r) (natT k) < σ.o r ∧ ∃ X, ρ.o r = psi (ρ.v r) X z ∧ X ≠ z ∧ isSucc X = false := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  have hqcl : q ∈ CL M r := by rw [hCLM]; simp
  have hpq : par M 0 q = some r := (mem_children_iff.mp (cl_mem_children hqcl)).2
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hqM : q < M.length := by omega
  -- `o_M(q) = Ω_{v(q)}`
  have hq' : par M 0 (r + L) = some (r + (q - r)) := by rw [show r + (q - r) = q by omega]; exact hq
  have hpq' : par M 0 (r + (q - r)) = some r := by rw [show r + (q - r) = q by omega]; exact hpq
  obtain ⟨_, _, _, Tclq, _⟩ := t2_qn_struct hX hJ hlen hr hq' (by omega) hpq'
  rw [show r + (q - r) = q by omega] at Tclq
  have hoq : ρ.o q = psi (ρ.v q) z z := by
    rw [o_cl_eq I.cons I.good hqM, Tclq]; rfl
  obtain ⟨_, hBot, hoM⟩ := leaf_M_side I hrM hCLM hoq
  -- the drop valuation of `M.take x`
  obtain ⟨hC0, hR0, hG0, -⟩ := t2_drop_ctxV3 I (Ctx.drop (by omega)) hlen
  have hv0 := v_take_of_untopped I hlen hrx (topP_C hM hS I hlen hr hq hqr) hC0
  obtain ⟨t1, ht1, hch⟩ := hRes.base _ hC0
  obtain ⟨ωT, hst, _, hωot, _, _, hvq⟩ := qn_take_t1LV3 hM hS I Ctx hlen hr hq hqr hCLM hC0
  have hVot : isOT (ρ.v r) = true := I.good.ot_v r hrM
  have ht1e : t1 = add (ρ.v r) ωT := by
    have h := app_left_cancel (ht1.symm.trans hst)
    exact (T.psi.inj h).1
  have ht1ot : isOT t1 = true := by rw [ht1e]; exact isOT_add hVot hωot
  have hVt : ρ.v r < t1 := (hch 0).1
  have hSot : isOT (sumN (one :: ((children M q).filter (fun d => decide (d < r + L))).map
      (bumpTerm M ρ q))) = true := by
    apply isOT_sumN
    intro t ht
    simp only [List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨d, _, rfl⟩
    · rfl
    · exact isOT_bumpTerm I.good q d
  -- the value in `N = M[k + 2]`
  have hlN : (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r)
      (k + 2)).length = r + (k + 2) * L := TRIO.gexp_length hlen
  have hkL : 2 * L ≤ (k + 2) * L := Nat.mul_le_mul_right L (by omega)
  have hGN := hGood (k + 2) (by omega) σ hCN
  have hval := seed_r_value_qnV3 hM hS I Ctx hz h2 hlen hr hq hqr hCLM hRes hC0 ⟨rk, hR0⟩ hv0 ht1
    hch (k + 2) (by omega) (fun m h1 _ τ hτ => hGood m h1 τ hτ) σ hCN
    (hGN.ot_o q (by rw [hlN]; omega)) (cl_vals hCN hGN (by rw [hlN]; omega)).2
  rw [show k + 2 - 1 = k + 1 by omega] at hval
  have hsz : ρ.v q ≠ z := by
    rw [hvq]
    obtain ⟨s, b, hs⟩ := omega_psi_form (succ (sumN (one ::
      ((children M q).filter (fun d => decide (d < r + L))).map (bumpTerm M ρ q))))
    rw [hs]; exact add_psi_ne_z _ _ _ _
  have hss : isSucc (ρ.v q) = false := by rw [hvq]; exact isSucc_add_omega_succ hSot _
  refine ⟨?_, _, hoM, app_om_ne_z _ _, isSucc_app_om _ hsz⟩
  rw [hoM, hval, fsD_psi (app_om_ne_z _ _) (isSucc_app_om _ hsz), fsD_app _ (by simp), fsD_sub hsz hss]
  refine psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, app_lt_app_left _ (psi_lt_psi_z_iff.mpr (Or.inl ?_))⟩)
  rw [hvq]
  exact fsD_lt_tqN hVot hSot ht1ot hVt k

end Ytosk.ALbB

#print axioms Ytosk.ALbB.base_qn
