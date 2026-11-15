/-
**vra-seed-c: `T2VRASeedC` from its last frame `T2VRASeedCLast` (2026-11-15, agent CpF).**

Case C (`q = P_0(x) ≠ r`, `q` not the last counted child of `r` in `M`).  In `N = M[n]` the counted children of `r` are
those of `M` followed by `q` (`seed_C_dataV3` and `cl_C` when no column upgrades from `x − 1`; `T2C2Kids` otherwise),
`v_N(r) = v_M(r)`, the children before the last one of `M` keep their values, and the last one of `M` keeps its subscript
with an argument that does not grow.  So every frame of `r` in `N` except the last one (the child `q`) is a frame of `M`
or the lowered last frame of `M`, and `QVRAt` there comes from `VSmallRAll M` (the proof of `vra_lift_sv`).  The levels of
`r` in `N` are levels of `M` (`T2VRAPre`).  What is left is the frame of `q`: `T2VRASeedCLast`.
-/
import Ytosk.V3KAG2Prefix

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **Residual (t2, C): the last frame of `r` in `M[n]`**, the child `q`, at the levels of `r` in `M[n]`.  The state
before `q` is built from the counted children of `r` in `M`, with their values in `M[n]`. -/
def T2VRASeedCLast (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) →
    ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
      ∀ u, LevAt (G2 M r L n) σ r u → QVRAt (ρ.v r) ((CL M r).map σ.o) (σ.o q) u

/-- `vra_lift_sv` with the last frame given at the levels of `N`. -/
theorem vra_lift_lastN {M N : Mat} {ρ σ : Valn} {i c0 x' : Nat} {Lc0 : List Nat}
    (hVM : VSmallRAll M ρ) (hCLM : CL M i = Lc0 ++ [c0]) (hCLN : CL N i = Lc0 ++ [c0, x'])
    (hvr : σ.v i = ρ.v i) (hLc : ∀ d ∈ Lc0, σ.o d = ρ.o d)
    (hc0 : ∀ s y, σ.o c0 = psi s y z → y ≠ z → ∃ yM, ρ.o c0 = psi s yM z ∧ y ≤ yM)
    (hlev : ∀ u, LevAt N σ i u → LevAt M ρ i u)
    (hlast : ∀ u, LevAt N σ i u → QVRAt (ρ.v i) ((Lc0 ++ [c0]).map σ.o) (σ.o x') u) :
    ∀ (Lc' : List Nat) (c : Nat) (R' : List Nat), CL N i = Lc' ++ c :: R' →
      ∀ u, LevAt N σ i u → QVRAt (σ.v i) (Lc'.map σ.o) (σ.o c) u := by
  intro Lc' c R' h u hu
  have hu' := hlev u hu
  rw [hCLN] at h
  rw [hvr]
  by_cases hR : R' = []
  · subst hR
    have h' : (Lc0 ++ [c0]) ++ [x'] = Lc' ++ [c] := by rw [← h]; simp
    obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
    simp only [List.cons.injEq, and_true] at h2
    subst h1; subst h2
    exact hlast u hu
  · have h1 : Lc0 ++ [c0] = Lc' ++ c :: R'.dropLast := by
      have := congrArg List.dropLast h
      rw [show Lc0 ++ [c0, x'] = (Lc0 ++ [c0]) ++ [x'] by simp, List.dropLast_concat,
        List.dropLast_append_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil hR] at this
      exact this
    by_cases hR2 : R'.dropLast = []
    · rw [hR2] at h1
      obtain ⟨h3, h4⟩ := List.append_inj' h1 rfl
      simp only [List.cons.injEq, and_true] at h4
      subst h3; subst h4
      have hLm : Lc0.map σ.o = Lc0.map ρ.o := List.map_congr_left hLc
      intro s y hsy ht hsp hu2 g hg
      have hy : y ≠ z := fun h0 => by rw [h0] at ht; exact T.not_lt_z _ ht.1
      obtain ⟨yM, hyM, hyy⟩ := hc0 s y hsy hy
      have hpp : psi s y z ≤ psi s yM z := by
        rcases (le_iff _ _).mp hyy with h5 | h5
        · exact psi_le_psi_of (Or.inr ⟨rfl, Or.inl h5⟩)
        · exact psi_le_psi_of (Or.inr ⟨rfl, Or.inr ⟨h5, le_refl _⟩⟩)
      rw [hLm] at ht ⊢
      exact (vsmallRAll_iff.mp hVM) i Lc0 c0 [] hCLM u hu' s yM hyM
        ⟨lt_of_lt_of_le ht.1 hyy, lt_of_lt_of_le ht.2 hpp⟩ (split_fst_ne_of_le hsp hyy) hu2 g hg
    · have hdl : (Lc' ++ c :: R'.dropLast).dropLast = Lc0 := by rw [← h1]; simp
      rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil hR2] at hdl
      have hLs : ∀ d ∈ Lc', d ∈ Lc0 := fun d hd => by rw [← hdl]; exact List.mem_append_left _ hd
      have hcs : c ∈ Lc0 := by rw [← hdl]; simp
      have hclM : CL M i = Lc' ++ c :: (R'.dropLast.dropLast ++ [c0]) := by rw [hCLM, ← hdl]; simp
      rw [List.map_congr_left (fun d hd => hLc d (hLs d hd)), hLc c hcs]
      exact (vsmallRAll_iff.mp hVM) i Lc' c _ hclM u hu'

/-- **`T2VRASeedC` at a step of type `t = 2`** from the last frame `T2VRASeedCLast`, the C1 seed data
(`SeedPFResV3.C1`), the C2 residual `T2C2Kids` and `T2VRAPre`. -/
theorem t2VRASeedC_of_last {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hB : T2BelowAtV3U M ρ)
    (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hC1 : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → CRel M ρ r L q ∧ T2SeedCBig M ρ r L q)
    (hC2 : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2Kids M ρ r L q)
    (hPre : T2VRAPre M ρ) (hLast : T2VRASeedCLast M ρ) : T2VRASeedC M := by
  have hM := Ctx.std
  have hS := Ctx.ne
  have I : Inv3W M ρ rk := coreW Ctx.S Ctx.I
  have hVM : VSmallRAll M ρ := Ctx.I.vra
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hGall := good3_expand_t2V3 hM hS I (Ctx.drop (len2_of_t2 Ctx hz h2)) hz h2
    (t2BelowXE_V3U hB hM hS I (Ctx.drop (len2_of_t2 Ctx hz h2)) hz h2) (t2CopyResV3 hM hS I hz h2)
  intro r L hlen hr hcase n hn σ hCN hGN Lc c R' hCL u hu
  obtain ⟨q, hq, hqr, hncl⟩ := hcase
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
  -- the counted children of `r` in `M[n]` are those of `M` followed by `q`
  obtain ⟨hCLN, hvr, hkid⟩ : CL (G2 M r L n) r = CL M r ++ [q] ∧ σ.v r = ρ.v r ∧
      ∀ Lc0 c0, CL M r = Lc0 ++ [c0] → (∀ d ∈ Lc0, σ.o d = ρ.o d) ∧
        ∀ s y, σ.o c0 = psi s y z → y ≠ z → ∃ yM, ρ.o c0 = psi s yM z ∧ y ≤ yM := by
    cases hu' : upg M (r + L - 1) with
    | none =>
      obtain ⟨hCR, hBig⟩ := hC1 r L q hlen hr hq hqr hncl hu'
      obtain ⟨τ0, hC0, hCLN, hσT, hvr⟩ := seed_C_dataV3 hB hM hS I Ctx hz h2 hlen hr hq hqr hncl hCR hBig hn hCN hGN
      have hCLM : CL M r = CL (M.take (r + L)) r := cl_C hM hS I hlen hr hq hqr hncl hu'
      have hc0 : T2SVc0 M ρ r L := t2SVc0_ofV3 I Ctx hlen hr
      refine ⟨by rw [hCLN, hCLM], hvr, fun Lc0 c0 hT => ?_⟩
      rw [hCLM] at hT
      obtain ⟨hLc0, hc0'⟩ := hc0 τ0 hC0 Lc0 c0 hT
      refine ⟨fun d hd => by rw [hσT d (by rw [hT]; exact List.mem_append_left _ hd)]; exact hLc0 d hd, ?_⟩
      intro s y hsy hy
      exact hc0' s y (by rw [← hσT c0 (by rw [hT]; simp)]; exact hsy) hy
    | some k => exact hC2 r L q k hlen hr hq hqr hncl hu' n hn σ hCN hGN
  have hlast := hLast r L hlen hr q hq hqr hncl n hn σ hCN hGN
  rcases List.eq_nil_or_concat (CL M r) with hT | ⟨Lc0, c0, hT0⟩
  · rw [hT] at hCLN hlast
    rw [hCLN] at hCL
    have hc : Lc = [] ∧ c = q := by
      rcases Lc with _ | ⟨a, l⟩
      · simp at hCL; exact ⟨rfl, hCL.1.symm⟩
      · simp at hCL
    obtain ⟨rfl, rfl⟩ := hc
    rw [hvr]; exact hlast u hu
  · have hT : CL M r = Lc0 ++ [c0] := by rw [hT0, List.concat_eq_append]
    obtain ⟨hσρ, hc0'⟩ := hkid Lc0 c0 hT
    exact vra_lift_lastN (x' := q) hVM hT (by rw [hCLN, hT]; simp) hvr hσρ hc0' (hlev hvr)
      (fun u hu => by have := hlast u hu; rw [hT] at this; exact this) Lc c R' hCL u hu

/-- **The residual `hSC` of `translation_order_res30`** from the last frame `T2VRASeedCLast` and three facts that the
chain of the top theorem derives from the other residuals: `T2BelowAtV3U`, the bundle `SeedPFResV3` (its field `C1`),
and the C2 residual `T2C2Kids` (these are the inputs of `hPre_of`). -/
theorem hSC_of_last (hBXU : T2AtV3 T2BelowAtV3U) (hPF : T2AtV3 (fun M ρ => SeedPFResV3 M ρ))
    (hK : T2AtV3 (fun M ρ => ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k →
      T2C2Kids M ρ r L q))
    (hLast : T2AtV3 (fun M ρ => T2VRASeedCLast M ρ)) :
    T2AtV3 (fun M _ => T2VRASeedC M) :=
  fun M ρ rk C hz h2 => t2VRASeedC_of_last (hBXU M ρ rk C hz h2) C hz h2 (hPF M ρ rk C hz h2).C1
    (hK M ρ rk C hz h2) (hPre_of hBXU hPF hK M ρ rk C hz h2) (hLast M ρ rk C hz h2)

/-- The last frame is an instance of `T2VRASeedC` (so `T2VRASeedCLast` is not stronger), given the shape of the
counted children of `r` in `M[n]`. -/
theorem t2VRASeedCLast_of {M : Mat} {ρ : Valn}
    (hShape : ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) →
      ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
        CL (G2 M r L n) r = CL M r ++ [q] ∧ σ.v r = ρ.v r)
    (hC : T2VRASeedC M) : T2VRASeedCLast M ρ := by
  intro r L hlen hr q hq hqr hncl n hn σ hCN hGN u hu
  obtain ⟨hCLN, hvr⟩ := hShape r L hlen hr q hq hqr hncl n hn σ hCN hGN
  have h := hC r L hlen hr ⟨q, hq, hqr, hncl⟩ n hn σ hCN hGN (CL M r) q [] hCLN u hu
  rw [hvr] at h
  exact h

#print axioms t2VRASeedC_of_last
#print axioms hSC_of_last
#print axioms t2VRASeedCLast_of

end Ytosk.ACpF
