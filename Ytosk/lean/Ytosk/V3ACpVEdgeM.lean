/-
**t = 2: the root edge `KAEdge` in terms of `M` (agent CpV, 2026-11-15).**

`KAEdge V V′ u` with `V = v_P(r)`, `V′ = v_N(r + L)`. The matrix gives (`vx_eq`, `vq_eq_gexp`, V3ExpT2X, V3ExpT2BD):
- `V′ = v_M(r) + 1`, or
- `q = P_0(x) ≠ r`, `r + L` upgrades to `q`, and `V′ = v_M(r) + last(v_N(q)) = v_N(q) = qnS M ρ r L q`
  `= v_M(r) + ω^(1 + Σ bump terms of q in M before x)` (`qnS_vxs`).

So when `v_P(r) = v_M(r)`:
- in the first case `V` is an initial part of `V′` and `KAEdge` holds (`kAEdge_of_prefix`),
- in the second case `KAEdge` is a statement about the values of `M` under its valuation `ρ`: the residual
  `RootEdgeMU M ρ u` at the level `u` of the copy frame, or the stronger `RootEdgeM` (the level `0` and the first
  two alternatives only, `KAEdge2`; this form is monotone in the level, `comps_sub_z`, and does not mention the
  copy frames).
`v_P(r) = v_M(r)` is proved for `n ≥ 3` (`vr_N`); for `n = 2` only `≤` is proved (`vr_take_le`). The frames with
`v_P(r) ≠ v_M(r)` keep the old statement: the residual `KAEdgeOff`.
-/
import Ytosk.V3ACpVKG

namespace Ytosk.ACpV

open T Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The root edge with its first two alternatives only: a component of a lost summand of `V` is `≤ Ω_{V′}`, or the
last summand of `V′` has the subscript `V`. It is monotone in the level. -/
def KAEdge2 (V V' u : T) : Prop :=
  ∀ q ∈ summands V, q ∉ summands V' → ∀ g ∈ comps u q, g ≤ psi V' z z ∨ lev (last V') = V

theorem kAEdge_of_2 {V V' u : T} (h : KAEdge2 V V' u) : KAEdge V V' u :=
  fun q hq hq' g hg => (h q hq hq' g hg).elim Or.inl (fun h' => Or.inr (Or.inl h'))

/-- **Residual on `M` alone** (the copy root upgrades to `q = P_0(x) ≠ r`): the root edge for `V = v_M(r)` and
`V′ = v_M(r) + ω^(1 + Σ bump terms of q before x)`, at the level `0`, with the first two alternatives. -/
def RootEdgeM (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    KAEdge2 (ρ.v r) (qnS M ρ r L q) z

/-- **The same residual at a level `u`** (the values are those of `M`; the level is the level of a copy frame). -/
def RootEdgeMU (M : Mat) (ρ : Valn) (u : T) : Prop :=
  ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    KAEdge (ρ.v r) (qnS M ρ r L q) u

/-- **Residual at the frames with `v_P(r) ≠ v_M(r)`** (possible only for `n = 2`): the root edge as before. -/
def KAEdgeOff (M : Mat) (ρ : Valn) (V V' u : T) : Prop :=
  (∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → V ≠ ρ.v r) → KAEdge V V' u

/-- The two-alternative root edge at the level `0` gives it at every level. -/
theorem kAEdge_of_zero {V V' u : T} (h : KAEdge2 V V' z) : KAEdge V V' u :=
  kAEdge_of_2 (fun q hq hq' g hg => h q hq hq' g (comps_sub_z u q g hg))

/-- **The shape of `v_N(r + L)`** at a step of type `t = 2`: `v_M(r) + 1`, or (`q = P_0(x) ≠ r`)
`qnS M ρ r L q = v_M(r) + ω^(1 + Σ bump terms of q in M before x)`. -/
theorem vx_shape_ctx {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : V3Main.StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L n : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r) (hn : 2 ≤ n)
    {σ : Valn} (hCN : Cons (G2 M r L n) σ) :
    σ.v (r + L) = app (ρ.v r) one ∨
      ∃ q, par M 0 (r + L) = some q ∧ q ≠ r ∧ σ.v (r + L) = qnS M ρ r L q := by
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
  have hqlt := par_lt M 0 _ _ hq
  have hrq : Anc0 M r q := anc0_par hA (by omega) hq
  have hqr' : r ≤ q := hrq.le
  have hqs : q ≠ r → col M (r + L) = bump M q ∧ ∀ i, par M 0 q = some i → col M q ≠ bump M i := by
    intro hqr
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
  have hxb : q ≠ r → col M (r + L) = bump M q := fun hqr => (hqs hqr).1
  have hr1 : par M 1 (r + L) = some r := par1_x_r (by omega) hX.z2 hX.loc.2.1 hr
  have hUM : UAT M := hX.toSInv.uat
  have hUN : UAT (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n) := by
    rw [← hexp n]; exact (sInvX_expand hX n).toSInv.uat
  obtain ⟨rkN, hRN⟩ : ∃ rk', Rk (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n) rk' := by
    obtain ⟨rk', h'⟩ := rk_expand_t2 hX hJ hz h2 I.rank n (by omega)
    rw [hexp n] at h'; exact ⟨rk', h'⟩
  have hvx := vx_eq hlen hL hA hq hd0e hn hd1e he2r h1lt hqb hr1 hxb hX.loc.2.2.1 hJ hX.r0p
    hUM hUN I.cons I.good hCN hRN
  rcases hvx with h1 | ⟨hqr, _, h3⟩
  · left
    rw [h1, add_one_eq_app]
  · right
    have hvq : σ.v q = qnS M ρ r L q := vq_eq_gexp hM hS I hz h2 hlen hr hn hCN hq hqr
    refine ⟨q, hq, hqr, ?_⟩
    rw [h3, hvq]; exact qnS_vxs M ρ r L q

/-- The residual at the level `0` gives it at every level. -/
theorem rootEdgeMU_of_M {M : Mat} {ρ : Valn} (h : RootEdgeM M ρ) (u : T) : RootEdgeMU M ρ u :=
  fun r L q hlen hr hq hqr => kAEdge_of_zero (h r L q hlen hr hq hqr)

/-- **The root edge at the copy frames** from the residual on the values of `M` at the levels of the copy frames,
and the frames with `v_P(r) ≠ v_M(r)`. -/
theorem t2VRAK_KAEdge_of_MU
    (hRM : V3Main.T2AtV3 (fun M ρ => T2VRAK (fun _ _ _ _ _ u => RootEdgeMU M ρ u) M))
    (hO : V3Main.T2AtV3 (fun M ρ => T2VRAK (fun V V' _ _ _ u => KAEdgeOff M ρ V V' u) M)) :
    V3Main.T2AtV3 (fun M _ => T2VRAK (fun V V' _ _ _ u => KAEdge V V' u) M) := by
  intro M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV
  by_cases hVM : ρP.v r = ρ.v r
  · show KAEdge (ρP.v r) (σ.v (r + L)) u
    rcases vx_shape_ctx C hz h2 hlen hr hn hCN with h1 | ⟨q, hq, hqr, h3⟩
    · rw [hVM, h1]
      exact kAEdge_of_prefix
    · rw [hVM, h3]
      exact hRM M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV
        r L q hlen hr hq hqr
  · refine hO M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV ?_
    intro r' L' hlen' hr' hEq
    have hrl : r' + L' = r + L := by omega
    rw [hrl, hr] at hr'
    cases hr'
    exact hVM hEq

/-- **The root edge at the copy frames** from the residual on `M` (level `0`) and the frames with
`v_P(r) ≠ v_M(r)`. -/
theorem t2VRAK_KAEdge_of_M
    (hRM : V3Main.T2AtV3 (fun M ρ => RootEdgeM M ρ))
    (hO : V3Main.T2AtV3 (fun M ρ => T2VRAK (fun V V' _ _ _ u => KAEdgeOff M ρ V V' u) M)) :
    V3Main.T2AtV3 (fun M _ => T2VRAK (fun V V' _ _ _ u => KAEdge V V' u) M) :=
  t2VRAK_KAEdge_of_MU
    (fun M ρ rk C hz h2 r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL u hu huV =>
      rootEdgeMU_of_M (hRM M ρ rk C hz h2) u) hO

/-- **The hypothesis `hAGP` of `translation_order_res30`** from `RootEdgeM`, `KAEdgeOff` and `KG3`. -/
theorem t2VRAK_KAG2P_of_M
    (hRM : V3Main.T2AtV3 (fun M ρ => RootEdgeM M ρ))
    (hO : V3Main.T2AtV3 (fun M ρ => T2VRAK (fun V V' _ _ _ u => KAEdgeOff M ρ V V' u) M))
    (hG : V3Main.T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => KG3 V a Lv cv u) M)) :
    V3Main.T2AtV3 (fun M _ => T2VRAK V3Main.SeedPF.KAG2P M) :=
  t2VRAK_KAG2P_of_edge3 (t2VRAK_KAEdge_of_M hRM hO) hG

#print axioms vx_shape_ctx
#print axioms t2VRAK_KAEdge_of_MU
#print axioms t2VRAK_KAEdge_of_M
#print axioms t2VRAK_KAG2P_of_M

end Ytosk.ACpV
