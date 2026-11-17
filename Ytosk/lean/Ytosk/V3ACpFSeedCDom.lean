/-
**vra-seed-c, C1: the last frame from a statement about `M` and `M.take x` only (2026-11-15, agent CpF).**

`T2VRASeedCLast` (V3ACpFSeedCLast) is the frame of `q` in every `M[n]`.  When no column upgrades from `x − 1` (C1), that
frame is explicit (`seed_last_CV3`): `o_N(q) = ψ_{s'}(…)` with `s' = qnS` (a term of `M`), the state before `q` is
`X₁ = t2X1 M r L τ` (the argument of `o(r)` in `M.take x`), and the levels of `r` in `M[n]` are levels of `M`.  So the
frame of `q` reduces to `T2VRACDomT`: the components of `s'` at a level `u ≤ V` of `r` in `M` are at most `Ω_{s'}`, at most
`X₁`, or below a component of `V`.  Neither `n` nor `M[n]` occurs in it.  It is the C1 analogue of `T2VRAQNDom`.
The C2 part of the last frame stays as it is (`T2VRASeedCLast2`).
-/
import Ytosk.V3ACpFSeedCLast

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **Residual (t2, C1): the components of `s' = qnS`** at the levels `u ≤ V` of `r` in `M`, against the state `X₁` of
`M.take x`. -/
def T2VRACDomT (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ∀ u, LevAt M ρ r u → ¬ lt (ρ.v r) u = true →
      ∀ g ∈ comps u (qnS M ρ r L q),
        g ≤ psi (qnS M ρ r L q) z z ∨ g ≤ t2X1 M r L τ ∨ ∃ d ∈ comps u (ρ.v r), g ≤ d

/-- **Residual (t2, C2): the last frame of `r` in `M[n]`** (`T2VRASeedCLast` at the C2 configurations). -/
def T2VRASeedCLast2 (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) →
    ∀ k, upg M (r + L - 1) = some k →
    ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
      ∀ u, LevAt (G2 M r L n) σ r u → QVRAt (ρ.v r) ((CL M r).map σ.o) (σ.o q) u

/-- **`T2VRASeedCLast`** from `T2VRACDomT` (C1) and `T2VRASeedCLast2` (C2). -/
theorem t2VRASeedCLast_of_dom {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hB : T2BelowAtV3U M ρ)
    (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hC1 : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → CRel M ρ r L q ∧ T2SeedCBig M ρ r L q)
    (hPre : T2VRAPre M ρ) (hDom : T2VRACDomT M ρ) (hLast2 : T2VRASeedCLast2 M ρ) :
    T2VRASeedCLast M ρ := by
  have hM := Ctx.std
  have hS := Ctx.ne
  have I : Inv3W M ρ rk := coreW Ctx.S Ctx.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hGall := good3_expand_t2V3 hM hS I (Ctx.drop (len2_of_t2 Ctx hz h2)) hz h2
    (t2BelowXE_V3U hB hM hS I (Ctx.drop (len2_of_t2 Ctx hz h2)) hz h2) (t2CopyResV3 hM hS I hz h2)
  intro r L hlen hr q hq hqr hncl n hn σ hCN hGN u hu
  cases hu' : upg M (r + L - 1) with
  | some k => exact hLast2 r L hlen hr q hq hqr hncl k hu' n hn σ hCN hGN u hu
  | none =>
    have hx : M.length - 1 = r + L := by omega
    have hrx : r < r + L := par_lt M 2 _ _ hr
    have hlen2 : 2 ≤ M.length := by omega
    have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
        TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
    have hexp : ∀ m, expand M m = G2 M r L m := by
      intro m
      have h := expand_eq_gexp M m hlen2 hzT (by rw [h2, hx]; exact hr)
      rw [h2, hx] at h
      simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
        Nat.add_sub_cancel_left] at h
      exact h
    have hGlow : ∀ m, 1 ≤ m → m < n → ∀ τ, Cons (G2 M r L m) τ → Good3 (G2 M r L m) τ :=
      fun m hm _ τ hτ => by rw [← hexp m] at hτ ⊢; exact hGall m hm τ hτ
    have hBS := t2BelowXS_V3U hB hM hS I (Ctx.drop (len2_of_t2 Ctx hz h2)) hz h2 hlen hr n hn hGlow σ hCN
      (fun j _ hj => ⟨hGN.ot_o j hj, hGN.ot_v j hj⟩)
    have hns : ∀ k, k < r → ¬ T2SeedCol M r L k := by
      intro k hk hsk
      rcases hsk with (⟨_, hkr⟩ | ⟨q, hq', hqr, hpq⟩) | ⟨q, hq', hqr, hkq⟩
      · omega
      · rw [par0_q_t2 hM hS I hlen hr hq' hqr] at hpq; cases hpq; omega
      · have := par_lt M 0 q r (par0_q_t2 hM hS I hlen hr hq' hqr); omega
    have hlev : σ.v r = ρ.v r → ∀ u, LevAt (G2 M r L n) σ r u → LevAt M ρ r u := by
      intro hvr u hu
      rcases hu with hu | hu
      · exact Or.inl (by rw [hu, hvr])
      · right
        refine pathLv_of_shapeXRU I.cons hCN (c := r) (fun k hk => ?_) (fun k u hk hku => ?_) u hu
        · have hkr : k < r := par_lt _ 0 r k hk
          exact (hBS k (by omega)).2.2.2.1 (hns k hkr)
        · have hkr : k < r := par_lt _ 0 r k hk
          exact hPre r L hlen hr n hn σ hCN hGN k (by omega) (hns k hkr) u hku
    obtain ⟨hCR, hBig⟩ := hC1 r L q hlen hr hq hqr hncl hu'
    have hFix := t2SeedCFix_ofV3 hM hS I Ctx hlen hr hq hqr hncl hCR hBig
    have hcnt := counted_take_last (M := M) (by omega) I.r0p I.z2 I.sd I.z1 I.uat
    rw [hx] at hcnt
    have hRk1 : Rk (M.take (r + L)) rk := rk_take (by omega) I.rank hcnt
    obtain ⟨τ0, hC0⟩ : ∃ τ0, Cons (M.take (r + L)) τ0 := ⟨_, cons_of_rk hRk1⟩
    obtain ⟨_, _, hCLN, hval, hvr, _, _, hoq, _, _⟩ :=
      seed_last_CV3 hM hS I Ctx hz h2 hlen hr hq hqr hncl hCR hFix hC0 hRk1 n hn hGlow σ hCN hGN
    have hv0 := v_take_of_untopped I hlen hrx (topP_C hM hS I hlen hr hq hqr) hC0
    have hCLM : CL M r = CL (M.take (r + L)) r := cl_C hM hS I hlen hr hq hqr hncl hu'
    have hstate : spArg (ρ.v r) z (sumN ((CL M r).map σ.o)) = t2X1 M r L τ0 := by
      rw [hCLM, List.map_congr_left hval]
      unfold t2X1
      rw [hv0]
    have huM : LevAt M ρ r u := hlev hvr u hu
    rw [hoq]
    intro s y hsy _ _ hu2 g hg
    simp only [psi.injEq] at hsy
    obtain ⟨rfl, -⟩ := hsy
    rw [hstate]
    rcases hDom r L hlen hr q hq hqr hncl hu' τ0 hC0 u huM hu2 g hg with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr h)

/-- **The residual `hSC` of `translation_order_res30`** from `T2VRACDomT` (C1, about `M` and `M.take x` only) and the
last frame at the C2 configurations, with the chain facts of `hSC_of_last`. -/
theorem hSC_of_dom (hBXU : T2AtV3 T2BelowAtV3U) (hPF : T2AtV3 (fun M ρ => SeedPFResV3 M ρ))
    (hK : T2AtV3 (fun M ρ => ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k →
      T2C2Kids M ρ r L q))
    (hDom : T2AtV3 (fun M ρ => T2VRACDomT M ρ)) (hLast2 : T2AtV3 (fun M ρ => T2VRASeedCLast2 M ρ)) :
    T2AtV3 (fun M _ => T2VRASeedC M) :=
  hSC_of_last hBXU hPF hK (fun M ρ rk C hz h2 =>
    t2VRASeedCLast_of_dom (hBXU M ρ rk C hz h2) C hz h2 (hPF M ρ rk C hz h2).C1
      (hPre_of hBXU hPF hK M ρ rk C hz h2) (hDom M ρ rk C hz h2) (hLast2 M ρ rk C hz h2))

#print axioms t2VRASeedCLast_of_dom
#print axioms hSC_of_dom

end Ytosk.ACpF
