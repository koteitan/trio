import Ytosk.V3AQNWeak
import Ytosk.V3LbT2Asm

namespace Ytosk.AQN
open T Classical V3Main V3Main.SeedPF WfExQ1 WfExQ2

/-- qn domination with the repaired own-level and lower-level alternatives. -/
def T2VRAQNDomN (M : Mat) (ρ : Valn) (r L q : Nat) (Lc : List Nat) : Prop :=
  ∀ u, LevAt M ρ r u → ¬ lt (ρ.v r) u = true → ∀ g ∈ comps u (qnS M ρ r L q),
    g ≤ psi (qnS M ρ r L q) z z ∨
      (g ≤ t2B (ρ.v r) ρ Lc ∨
        (u ≠ ρ.v r ∧ g ≤ app (t2B (ρ.v r) ρ Lc) (psi (qnS M ρ r L q) z z))) ∨
      ∃ d ∈ comps u (ρ.v r), g ≤ d

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
  {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
  (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {Lc : List Nat} (hCL : CL M r = Lc ++ [q])
include hM hS I hlen hr hq hqr hCL

/-- The own level has no corner; all other levels use the weak qn bound. -/
theorem t2VRAQNDomN_holds : T2VRAQNDomN M ρ r L q Lc := by
  intro u hu huV g hg
  by_cases he : u = ρ.v r
  · subst u
    obtain ⟨hSot, hvq⟩ := qn_vq_eq hM hS I hlen hr hq hqr
    have hg0 := hg
    unfold qnS at hg
    rcases comps_add _ _ _ g hg with h | h
    · exact Or.inr (Or.inr ⟨g, h, le_refl _⟩)
    · have hlt := qn_omega_comp_lt hM hS I hlen hr hq hqr hCL _ hu huV g h
      rcases qn_cases hSot hvq h hlt with h1 | h1 | ⟨hB, g', hg0', hg', rfl⟩
      · exact Or.inr (Or.inl (Or.inl h1))
      · exact Or.inl h1
      · exact False.elim (qn_no_corner_V hM hS I hlen hr hq hqr hCL hB hg0' hg0)
  · rcases t2VRAQNDomW_holds hM hS I hlen hr hq hqr hCL u hu huV g hg with h | h
    · exact Or.inr (Or.inl (Or.inr ⟨he, h⟩))
    · exact Or.inr (Or.inr h)

end
end Ytosk.AQN

#print axioms Ytosk.AQN.t2VRAQNDomN_holds

/-! N-version consumers of the repaired seed upper bound. -/

namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


theorem t2VRASeed_ofV3UN {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hB : T2BelowAtV3U M ρ)
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hVM : VSmallRAll M ρ) (hRes : SeedPFResV3 M ρ) (hPre : T2VRAPre M ρ)
    (hQN : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc)
    (hSVC : T2VRASeedSVC M)
    (hCQ : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2QKids M r L q) : T2VRASeed M := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hGall := good3_expand_t2V3 hM hS I (Ctx.drop (len2_of_t2 Ctx hz h2)) hz h2
    (t2BelowXE_V3U hB hM hS I (Ctx.drop (len2_of_t2 Ctx hz h2)) hz h2) (t2CopyResV3 hM hS I hz h2)
  have hlen1 : 1 ≤ M.length := by
    rcases hM0 : M with _ | _
    · rw [hM0] at hz; exact absurd rfl hz
    · simp
  have hRk1 : Rk (M.take (M.length - 1)) rk :=
    rk_take (by omega) I.rank (counted_take_last (M := M) hlen1 I.r0p I.z2 I.sd I.z1 I.uat)
  have hC1 := cons_of_rk hRk1
  set τ0 := rhsIt (M.take (M.length - 1)) (rkBound (M.take (M.length - 1)) rk) with hτ0
  intro r L hlen hr n hn σ hCN hGN i hsc Lc c R' hCL u hu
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
  have hC0 : Cons (M.take (r + L)) τ0 := by rw [← hx]; exact hC1
  have hR0 : Rk (M.take (r + L)) rk := by rw [← hx]; exact hRk1
  -- the columns before `r` are not seeds
  have hns : ∀ k, k < r → ¬ T2SeedCol M r L k := by
    intro k hk hsk
    rcases hsk with (⟨_, hkr⟩ | ⟨q, hq, hqr, hpq⟩) | ⟨q, hq, hqr, hkq⟩
    · omega
    · rw [par0_q_t2 hM hS I hlen hr hq hqr] at hpq; cases hpq; omega
    · have := par_lt M 0 q r (par0_q_t2 hM hS I hlen hr hq hqr); omega
  -- the levels of `r` in `N` are levels of `M`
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
  by_cases hqr : par M 0 (r + L) = some r
  · -- q = r: the seed is `r`
    have hir : i = r := by
      rcases hsc with (⟨_, h⟩ | ⟨q, hq, hqr', _⟩) | ⟨q, hq, hqr', _⟩
      · exact h
      · rw [hqr] at hq; cases hq; exact absurd rfl hqr'
      · rw [hqr] at hq; cases hq; exact absurd rfl hqr'
    subst i
    by_cases hux : upg M (r + L - 1) = some (r + L)
    · exact hSVC r L hlen hr (Or.inl ⟨hqr, hux⟩) n hn σ hCN hGN Lc c R' hCL u hu
    · have hXu : ∀ j, upg M j ≠ some (r + L) := by
        intro j hj
        have := upg_last_eq hlen hj
        rw [this] at hj; exact hux hj
      obtain ⟨Lc0, hLc0⟩ := cl_qr I.z2 hlen hr hqr hXu
      obtain ⟨Y, hox, _, hCLN, hvr, hLc⟩ :=
        seed_last_qrV3 hM hS I Ctx hz h2 hlen hr hqr hXu hLc0 (hRes.qr r L hlen hr hqr hXu Lc0 hLc0) hC0 ⟨rk, hR0⟩
          n hn hGlow σ hCN
      refine vra_lift hVM hLc0 hCLN hvr hLc (hlev hvr) (fun u _ => ?_) Lc c R' hCL u hu
      rw [hox]
      intro s y hsy _ _ _ g hg
      simp only [psi.injEq] at hsy
      obtain ⟨rfl, -⟩ := hsy
      rcases comps_succ_sub u g hg with h | h
      · left; rw [h]; exact z_le _
      · exact Or.inr (Or.inr ⟨g, h, le_refl _⟩)
  · -- q ≠ r
    obtain ⟨q, hq⟩ : ∃ q, par M 0 (r + L) = some q :=
      par0_some_of hrx (anc0_e0_lt (anc0_of_par M 2 r (r + L) hr) (by omega))
    have hqr' : q ≠ r := fun h => hqr (by rw [hq, h])
    have hir : i = r ∨ i = q := by
      rcases hsc with (⟨h, _⟩ | ⟨q', hq', _, hpq⟩) | ⟨q', hq', _, h⟩
      · exact absurd h hqr
      · rw [hq] at hq'; cases hq'
        rw [par0_q_t2 hM hS I hlen hr hq hqr'] at hpq; cases hpq; exact Or.inl rfl
      · rw [hq] at hq'; cases hq'; exact Or.inr h
    by_cases hcl : ∃ Lc0, CL M r = Lc0 ++ [q]
    · obtain ⟨Lc0, hLc0⟩ := hcl
      obtain ⟨ft, hCLN, hCLNq, hvr, hLc, hvx, hvq, hoq, _, _⟩ :=
        seed_last_qnV3 hM hS I Ctx hz h2 hlen hr hq hqr' hLc0 (hRes.qn r L q hlen hr hq hqr' Lc0 hLc0) hC0
          ⟨rk, hR0⟩ n hn hGlow σ hCN
      rcases hir with hir | hir <;> subst i
      · refine vra_lift hVM hLc0 hCLN hvr hLc (hlev hvr) (fun u hu' => ?_) Lc c R' hCL u hu
        rw [hoq]
        intro s y hsy _ _ hu2 g hg
        simp only [psi.injEq] at hsy
        obtain ⟨rfl, -⟩ := hsy
        exact hQN r L q hlen hr hq hqr' Lc0 hLc0 u hu' hu2 g hg
      · -- the frame of `q`: its only child has the subscript `v_N(q)`
        rw [hCLNq] at hCL
        have hc : c = r + L ∧ Lc = [] := by
          rcases Lc with _ | ⟨a, l⟩
          · simp at hCL; exact ⟨hCL.1.symm, rfl⟩
          · simp at hCL
        obtain ⟨rfl, rfl⟩ := hc
        have hxN : r + L < (G2 M r L n).length := by
          rw [TRIO.gexp_length hlen]
          have : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
          omega
        obtain ⟨y0, hy0⟩ := o_psi_sub hCN hxN
        rw [sf_ot (hGN.ot_v _ hxN), hvx, ← hvq] at hy0
        exact qVRAt_self ⟨y0, hy0⟩
    · rcases hir with hir | hir <;> subst i
      · exact hSVC r L hlen hr (Or.inr ⟨q, hq, hqr', hcl⟩) n hn σ hCN hGN Lc c R' hCL u hu
      · -- the frame of `q` in the C case: as in qn
        obtain ⟨hCLNq, hvxq⟩ : CL (G2 M r L n) q = [r + L] ∧ σ.v (r + L) = σ.v q := by
          cases hu : upg M (r + L - 1) with
          | none =>
            obtain ⟨hCR, hBig⟩ := hRes.C1 r L q hlen hr hq hqr' hcl hu
            have hFix := t2SeedCFix_ofV3 hM hS I Ctx hlen hr hq hqr' hcl hCR hBig
            obtain ⟨_, _, _, _, _, hvx, hvq, _, hCLNq, _⟩ :=
              seed_last_CV3 hM hS I Ctx hz h2 hlen hr hq hqr' hcl hCR hFix hC0 hR0 n hn hGlow σ hCN hGN
            exact ⟨hCLNq, hvx.trans hvq.symm⟩
          | some k => exact hCQ r L q k hlen hr hq hqr' hcl hu n hn σ hCN hGN
        rw [hCLNq] at hCL
        have hc : c = r + L ∧ Lc = [] := by
          rcases Lc with _ | ⟨a, l⟩
          · simp at hCL; exact ⟨hCL.1.symm, rfl⟩
          · simp at hCL
        obtain ⟨rfl, rfl⟩ := hc
        have hxN : r + L < (G2 M r L n).length := by
          rw [TRIO.gexp_length hlen]
          have : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
          omega
        obtain ⟨y0, hy0⟩ := o_psi_sub hCN hxN
        rw [sf_ot (hGN.ot_v _ hxN), hvxq] at hy0
        exact qVRAt_self ⟨y0, hy0⟩
end
end Ytosk.V3Main.SeedPF

namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


theorem t2VRASeed_ofV3N {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hB : T2BelowAtV3U M ρ)
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hVM : VSmallRAll M ρ) (hRes : SeedPFResV3 M ρ) (hPre : T2VRAPre M ρ)
    (hQN : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc)
    (hC : T2VRASeedC M)
    (hCQ : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2QKids M r L q) : T2VRASeed M :=
  t2VRASeed_ofV3UN hB hM hS I Ctx hz h2 hVM hRes hPre hQN
    (t2VRASeedSVC_ofV3U hB hM hS I Ctx hz h2 hVM hPre (fun r L hlen hr _ => t2SVc0_ofV3 I Ctx hlen hr) hC) hCQ
end
end Ytosk.V3Main.SeedPF

namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


theorem t2SeedQNDom_ofFN {M : Mat} {ρ : Valn} {r L q : Nat} {Lc : List Nat} (hVot : isOT (ρ.v r) = true)
    (hF : T2SeedQNDomF M ρ r L q Lc) (hV : Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc) : T2SeedQNDom M ρ r L q Lc := by
  refine ⟨hF, fun g hg => ?_⟩
  rcases hV (ρ.v r) (Or.inl rfl) (fun h => lt_irrefl' _ h) g hg with h | h | ⟨d, hd, _⟩
  · exact Or.inl h
  · exact Or.inr (h.resolve_right (fun h => h.1 rfl))
  · rw [comps_self_nil hVot] at hd; simp at hd
end
end Ytosk.V3Main.SeedPF

namespace Ytosk.V3Main.SeedPF
section
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false


theorem seedVFResV3R7_ofN {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (I : Inv3W M ρ rk) (h : SeedVFResV3R8 M ρ)
    (hQN : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      ∀ Lc, CL M r = Lc ++ [q] → Ytosk.AQN.T2VRAQNDomN M ρ r L q Lc) : SeedVFResV3R7 M ρ :=
  ⟨h.pf, fun r L q hlen hr hq hqr Lc hLc => t2SeedQNDom_ofFN (I.good.ot_v r (by omega))
    (h.qnDomF r L q hlen hr hq hqr Lc hLc) (hQN r L q hlen hr hq hqr Lc hLc), h.cDom, h.C2r⟩
end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.V3Main.SeedPF.t2VRASeed_ofV3UN
#print axioms Ytosk.V3Main.SeedPF.t2VRASeed_ofV3N
#print axioms Ytosk.V3Main.SeedPF.t2SeedQNDom_ofFN
#print axioms Ytosk.V3Main.SeedPF.seedVFResV3R7_ofN
